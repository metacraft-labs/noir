//! End-to-end test of the platform-agnostic tracing entry point, cross-checked
//! against the native `.ct` container.
//!
//! `noir_tracer_wasm::trace_artifact` is exactly the code the wasm module runs:
//! a serialized `ProgramArtifact` plus a `Prover.toml` string go in, an
//! in-memory event stream comes out, and nothing inside it touches the
//! filesystem, the environment or a process. Running it natively is how we
//! assert on the result without standing up a JS host; that the same source
//! builds for `wasm32-unknown-unknown` is verified by
//! `cd tooling/tracer_wasm && cargo build --release`.
//!
//! **No mocks.** The artifact comes from the real `nargo` binary compiling a
//! real `test_programs/trace` fixture through the real debugging compile path,
//! the trace comes from the real debugger driving the real ACVM, and the
//! expected numbers come from running the real Nim CTFS writer over the same
//! fixture and decoding the container with the real `ct-print`. The point of
//! the test is precisely that the in-memory path and the container path agree,
//! so substituting a double on either side would destroy its meaning.
//!
//! When `nargo` has not been built these tests **panic**, naming what is missing
//! and the command that supplies it — the convention
//! `tooling/tracer/tests/test_tracer.rs` carries and the reason it carries it:
//! `cargo test` CAPTURES stderr for a test that PASSES, so a `SKIP:` line
//! printed from inside a returning test is the one diagnostic the runner
//! swallows, and the suite reports `ok. 6 passed` over a tree that ran nothing.
//! `CODETRACER_TRACER_TESTS_ALLOW_SKIP=1` downgrades the panic to a skip while
//! iterating locally, and `prerequisites_are_present_or_the_run_is_declared_vacuous`
//! is the guard that keeps THAT from being green over nothing: it ignores the
//! opt-out.

use std::path::PathBuf;
use std::process::Command;

use codetracer_trace_types::{EventLogKind, TraceLowLevelEvent};
use noir_tracer_wasm::{MemoryTrace, trace_artifact};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("noir workspace root above tooling/tracer_wasm")
        .to_path_buf()
}

/// Whether a missing prerequisite may be skipped rather than panicked over.
///
/// The same variable `tooling/tracer/tests/test_tracer.rs` reads, so one export
/// governs both suites.
fn skipping_allowed() -> bool {
    matches!(std::env::var("CODETRACER_TRACER_TESTS_ALLOW_SKIP").as_deref(), Ok("1") | Ok("true"))
}

/// The knob the vacuity guard is calibrated with: pretend `nargo` is absent on a
/// machine where it is present.
///
/// Without it "these tests panic when `nargo` is missing" is a claim nobody on a
/// developed checkout can test, because every such checkout has built one — and
/// an untested refusal is how the silent skip survived here in the first place.
fn nargo_pretend_missing() -> bool {
    matches!(
        std::env::var("CODETRACER_TRACER_TESTS_PRETEND_NARGO_MISSING").as_deref(),
        Ok("1") | Ok("true")
    )
}

fn nargo_path() -> Option<PathBuf> {
    if nargo_pretend_missing() {
        return None;
    }
    if let Ok(p) = std::env::var("CODETRACER_NARGO_BIN") {
        let p = PathBuf::from(p);
        if p.exists() {
            return Some(p);
        }
    }
    let root = workspace_root();
    ["target/debug/nargo", "target/release/nargo"].iter().map(|s| root.join(s)).find(|p| p.exists())
}

const NARGO_REMEDY: &str = "build it with `cargo build -p nargo_cli --bin nargo`, \
     or set CODETRACER_NARGO_BIN to one";

fn locate_nargo(test_name: &str) -> Option<PathBuf> {
    let found = nargo_path();
    if found.is_none() {
        if skipping_allowed() {
            eprintln!("SKIP: {test_name} requires the workspace `nargo` binary; {NARGO_REMEDY}.");
            return None;
        }
        panic!(
            "{test_name} requires the workspace `nargo` binary and there is none: {NARGO_REMEDY}. \
             This is a PANIC and not a skip because `cargo test` captures a passing test's stderr, \
             so a returning test reports `ok` over a run that traced nothing. Set \
             CODETRACER_TRACER_TESTS_ALLOW_SKIP=1 to downgrade it while iterating locally."
        );
    }
    found
}

/// Produce the debug-instrumented artifact for `fixture`, plus its inputs.
///
/// `nargo compile` is deliberately NOT used: the source-level debug
/// instrumenter -- which injects the `__debug_var_assign` / `__debug_fn_enter`
/// oracle calls the tracer reads frames and variables from -- only runs on the
/// debugging compile path. `nargo trace --emit-debug-artifact` runs that path
/// and hands out exactly the artifact a wasm host would be given.
fn debug_artifact_for(test_name: &str, fixture: &str) -> Option<(String, String)> {
    let nargo = locate_nargo(test_name)?;
    let root = workspace_root();
    let dir = root.join("test_programs/trace").join(fixture);

    // A fixture without a `Prover.toml` is traced with empty inputs, which is
    // what `nargo trace` does for a `main` without parameters. A fixture that
    // has parameters and lost its inputs file then fails in `trace_artifact`
    // with the ABI error naming the missing parameter, not here.
    let inputs_path = dir.join("Prover.toml");

    // Per-*test* scratch dir, not per-fixture: three tests here compile
    // `a_1_mul`, cargo runs them in parallel by default, and they were all
    // writing `artifact.json` at the same shared path. The reader then saw one
    // `nargo` process's JSON with another's tail spliced on
    // ("trailing characters at line 1 column ..."), which looks like a tracer
    // defect and is not one.
    let tmp = std::env::temp_dir().join(format!("noir_tracer_wasm_{test_name}_{fixture}"));
    std::fs::create_dir_all(&tmp).expect("temp dir");
    let artifact_path = tmp.join("artifact.json");
    let out = Command::new(&nargo)
        .arg("--program-dir")
        .arg(&dir)
        .arg("trace")
        .arg("--out-dir")
        .arg(&tmp)
        .arg("--emit-debug-artifact")
        .arg(&artifact_path)
        .output()
        .expect("nargo trace");
    // These programs fail by an assertion of their own: recorded, and then an error.
    let status = i32::from(matches!(
        fixture,
        "a_7_looper" | "assert" | "assert_message" | "hoist_instructions"
    ));
    assert_eq!(
        out.status.code(),
        Some(status),
        "nargo trace of {fixture}: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let artifact = std::fs::read_to_string(&artifact_path).expect("debug artifact");
    let inputs = if inputs_path.exists() {
        std::fs::read_to_string(&inputs_path).expect("Prover.toml")
    } else {
        String::new()
    };
    Some((artifact, inputs))
}

/// The one test that ignores `CODETRACER_TRACER_TESTS_ALLOW_SKIP`.
///
/// With the opt-out set and `nargo` absent every other test in this file returns
/// early and reports `ok`, and `cargo test` swallows the `SKIP:` lines — so the
/// summary line says the suite passed. Only a FAILING test can reach that line.
/// This one therefore refuses the opt-out and says both what is missing and what
/// the run's result actually means.
#[test]
fn prerequisites_are_present_or_the_run_is_declared_vacuous() {
    let Some(nargo) = nargo_path() else {
        panic!(
            "THIS RUN IS VACUOUS: there is no workspace `nargo`, so every other test in this \
             file traced nothing. {NARGO_REMEDY}. This test ignores \
             CODETRACER_TRACER_TESTS_ALLOW_SKIP on purpose — it is the only mechanism that can \
             mark the summary line, because `cargo test` captures a passing test's stderr."
        );
    };
    // With the binary present this is a real, if cheap, measurement rather than a
    // tautology: it is the path every other test spawns.
    assert!(nargo.is_file(), "{nargo:?} is not a file");
}

fn count<F: Fn(&TraceLowLevelEvent) -> bool>(t: &MemoryTrace, f: F) -> usize {
    t.events.iter().filter(|e| f(e)).count()
}

fn steps(t: &MemoryTrace) -> usize {
    count(t, |e| matches!(e, TraceLowLevelEvent::Step(_)))
}

/// Non-toplevel calls. `ct-print`'s `counts.calls` reports the call *tree*
/// below the root, so the `<toplevel>` call is excluded on both sides.
fn calls(t: &MemoryTrace) -> usize {
    count(t, |e| matches!(e, TraceLowLevelEvent::Call(_))) - 1
}

fn io_events(t: &MemoryTrace) -> usize {
    count(t, |e| matches!(e, TraceLowLevelEvent::Event(_)))
}

/// The counts `ct-print --full` reports for the `.ct` container the native
/// `nargo trace` produces from the same fixture.
///
/// Regenerate with:
/// ```text
/// nargo --program-dir test_programs/trace/<f> trace --out-dir /tmp/x
/// ct-print --full --strip-paths /tmp/x/<f>.ct | jq .counts
/// ```
const NATIVE_COUNTS: &[(&str, usize, usize, usize, usize)] = &[
    // fixture,            steps, calls, paths, io_events
    ("a_1_mul", 14, 1, 1, 0),
    ("a_2_function_calls", 20, 5, 1, 0),
    ("a_3_two_files", 15, 3, 3, 0),
    ("assert", 12, 1, 1, 1),
    ("a_7_looper", 92, 2, 2, 11),
    // The one fixture whose `main` takes no parameters, and so ships no
    // `Prover.toml`: it is traced with empty inputs, as `nargo trace` does.
    ("double_loops", 28, 1, 2, 4),
];

#[test]
fn in_memory_trace_matches_the_native_container() {
    for &(fixture, want_steps, want_calls, want_paths, want_io) in NATIVE_COUNTS {
        let Some((artifact, inputs)) =
            debug_artifact_for("in_memory_trace_matches_the_native_container", fixture)
        else {
            return;
        };
        let t = trace_artifact(&artifact, &inputs, false)
            .unwrap_or_else(|e| panic!("tracing {fixture}: {e}"));

        assert_eq!(steps(&t), want_steps, "{fixture}: steps");
        assert_eq!(calls(&t), want_calls, "{fixture}: calls");
        assert_eq!(t.paths.len(), want_paths, "{fixture}: paths ({:?})", t.paths);
        assert_eq!(io_events(&t), want_io, "{fixture}: io_events");
    }
}

/// A program whose `main` takes no parameters needs no inputs file, and is
/// traced with empty inputs exactly as `nargo trace` traces it
/// (`noir_artifact_cli::fs::inputs::read_inputs_from_file` returns an empty
/// map when the ABI has no parameters and there is no file).
#[test]
fn a_parameterless_program_traces_without_an_inputs_file() {
    let Some((artifact, inputs)) =
        debug_artifact_for("a_parameterless_program_traces_without_an_inputs_file", "double_loops")
    else {
        return;
    };
    assert!(inputs.is_empty(), "double_loops ships no Prover.toml: {inputs:?}");
    let t = trace_artifact(&artifact, &inputs, false).expect("tracing double_loops");
    let printed: Vec<&str> = t
        .events
        .iter()
        .filter_map(|e| match e {
            TraceLowLevelEvent::Event(r) => Some(r.content.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(printed, vec!["---Test\n"; 4], "two loops of two iterations each print once");
}

/// Empty inputs are only enough for a parameterless `main`: a program with
/// parameters is refused, naming the parameter it was not given.
#[test]
fn empty_inputs_are_refused_for_a_program_with_parameters() {
    let Some((artifact, _)) =
        debug_artifact_for("empty_inputs_are_refused_for_a_program_with_parameters", "a_1_mul")
    else {
        return;
    };
    let err = trace_artifact(&artifact, "", false).expect_err("a_1_mul takes x, y and z");
    let message = err.to_string();
    assert!(message.contains("`x`"), "the refusal names the missing parameter: {message}");
}

#[test]
fn records_capabilities_paths_and_line_lengths() {
    let Some((artifact, inputs)) =
        debug_artifact_for("records_capabilities_paths_and_line_lengths", "a_1_mul")
    else {
        return;
    };
    let t = trace_artifact(&artifact, &inputs, false).expect("tracing a_1_mul");

    // `trace_circuit` latches all three column capabilities before any step.
    assert!(t.capabilities.column_aware_steps);
    assert!(t.capabilities.column_breakpoints);
    assert!(t.capabilities.column_motions);

    assert!(t.paths[0].ends_with("src/main.nr"), "paths: {:?}", t.paths);
    // The per-line byte-length table the CTFS column decoder needs was captured
    // from `DebugArtifact.file_map`, in memory, with no file read.
    assert!(!t.line_lengths[0].is_empty());

    // ...and so was the source text itself, from the same in-memory
    // `DebugFile::source`. Without it a host encoding a container from this
    // trace would produce one that steps through code it cannot display; see
    // `noir_tracer::TraceSink::register_source_view`.
    assert_eq!(t.source_views.len(), t.paths.len(), "one embedded source per path");
    let view = &t.source_views[0];
    assert_eq!(view.path_id.0, 0, "the view must be filed under its own path id");
    assert_eq!(view.view_kind, noir_tracer::SOURCE_VIEW_KIND_RAW);
    assert!(view.sourcemap.is_empty(), "raw views carry no sourcemap");
    let compiled = String::from_utf8(view.content.clone()).expect("Noir source is UTF-8");
    assert!(
        compiled.contains("fn main"),
        "the embedded text must be the compiled a_1_mul source; got {compiled:?}"
    );
    assert_eq!(
        view.content.len(),
        // `compute_line_lengths` excludes the terminator from each line's
        // count, so summing it and adding the newlines back must reproduce the
        // byte length of the text the view carries. This is what ties the two
        // derivations to the *same* path id: a view filed under the wrong path
        // would disagree here.
        {
            let lens: usize = t.line_lengths[0].iter().map(|n| *n as usize).sum();
            let newlines = compiled.matches('\n').count();
            lens + newlines
        },
        "line_lengths and the embedded source must describe the same text"
    );

    // No workdir was supplied, so none was recorded -- the recorder no longer
    // invents one from `std::env::current_dir()`.
    assert_eq!(t.workdir, None);
}

/// The column survives the wasm boundary, and the two sequences stay in step.
///
/// A `StepRecord` has no column field, so `MemoryTrace::step_columns` is the only
/// place a wasm-side recording's columns can live. Three things are asserted and
/// each fails differently: the lengths agree (a sink that pushed a `Step` without
/// a column, or the reverse, desynchronises every later step's column); the entry
/// step carries none (it is `TraceSink::start`'s, at line 1, and there is no
/// column to have); and **at least one recorded step carries one**, which is what
/// a sink that dropped the column — the state this crate shipped in — could not
/// satisfy. Without that third assertion an all-`None` vector passes the first two.
#[test]
fn columns_travel_beside_the_step_stream() {
    let Some((artifact, inputs)) =
        debug_artifact_for("columns_travel_beside_the_step_stream", "a_2_function_calls")
    else {
        return;
    };
    let t = trace_artifact(&artifact, &inputs, false).expect("tracing a_2_function_calls");

    assert_eq!(
        t.step_columns.len(),
        steps(&t),
        "one column slot per Step event; got {} slots for {} steps",
        t.step_columns.len(),
        steps(&t)
    );
    assert_eq!(t.step_columns[0], None, "the entry step has no column");

    let with_column = t.step_columns.iter().filter(|c| c.is_some()).count();
    assert!(
        with_column > 0,
        "no step carried a column, which is what dropping it looks like: {:?}",
        t.step_columns
    );
    // Every column the tracer records is a 1-based source column.
    for (i, c) in t.step_columns.iter().enumerate() {
        if let Some(col) = c {
            assert!(col.0 >= 1, "step {i} carries column {}, which is not 1-based", col.0);
        }
    }
}

/// The `<toplevel>` Call must reach the stream before the entry Step.
///
/// CodeTracer's `TraceProcessor` opens a frame on a `Call` and attributes each
/// following `Step` to whatever frame is open. A `Step` that arrives with none
/// open makes it synthesize a `<top-level>` frame, and that synthetic frame
/// shadows both this recording's `<toplevel>` and the program's `main` —
/// measured through the real `replay-server` over DAP as a three-frame stack
/// with `main` absent, against one frame named `main` from the `.ct` container
/// the native writer produces for the same fixture.
///
/// This is an ordering claim about two events, so it is only meaningful if
/// both events exist; the counts are asserted first so a stream that lost its
/// steps or its calls fails here rather than passing vacuously.
#[test]
fn the_entry_call_precedes_the_entry_step() {
    let Some((artifact, inputs)) =
        debug_artifact_for("the_entry_call_precedes_the_entry_step", "a_1_mul")
    else {
        return;
    };
    let t = trace_artifact(&artifact, &inputs, false).expect("tracing a_1_mul");

    // a_1_mul's numbers, from NATIVE_COUNTS above: 14 steps and, counting the
    // `<toplevel>` call that `calls()` excludes, 2 calls.
    assert_eq!(steps(&t), 14, "a_1_mul: steps");
    assert_eq!(calls(&t) + 1, 2, "a_1_mul: calls including <toplevel>");

    let first_call = t
        .events
        .iter()
        .position(|e| matches!(e, TraceLowLevelEvent::Call(_)))
        .expect("a stream with 2 calls has a first one");
    let first_step = t
        .events
        .iter()
        .position(|e| matches!(e, TraceLowLevelEvent::Step(_)))
        .expect("a stream with 14 steps has a first one");
    assert!(
        first_call < first_step,
        "the entry Call is at index {first_call} and the entry Step at {first_step}; \
         a Step ahead of every Call makes the replay engine invent a frame that \
         shadows both <toplevel> and main"
    );

    // ...and the call that opens the frame must be `<toplevel>` itself, not
    // `main`'s. An entry Step moved after `main`'s call would satisfy the
    // ordering above while still leaving the toplevel frame unopened.
    let TraceLowLevelEvent::Call(entry) = &t.events[first_call] else {
        unreachable!("selected by matches! above")
    };
    let toplevel_id = t
        .events
        .iter()
        .find_map(|e| match e {
            TraceLowLevelEvent::Function(f) if f.name == "<toplevel>" => Some(f),
            _ => None,
        })
        .map(|_| 0usize)
        .expect("the recorder interns <toplevel> as function id 0");
    assert_eq!(entry.function_id.0, toplevel_id, "the first Call must open the <toplevel> frame");
}

#[test]
fn call_tree_names_are_recorded_in_call_order() {
    let Some((artifact, inputs)) =
        debug_artifact_for("call_tree_names_are_recorded_in_call_order", "a_2_function_calls")
    else {
        return;
    };
    let t = trace_artifact(&artifact, &inputs, false).expect("tracing a_2_function_calls");

    let functions: Vec<&str> = t
        .events
        .iter()
        .filter_map(|e| match e {
            TraceLowLevelEvent::Function(f) => Some(f.name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(functions, vec!["<toplevel>", "main", "foo", "bar"]);
}

#[test]
fn assertion_failure_becomes_an_error_event() {
    let Some((artifact, inputs)) =
        debug_artifact_for("assertion_failure_becomes_an_error_event", "assert")
    else {
        return;
    };
    let t = trace_artifact(&artifact, &inputs, false).expect("tracing assert");

    let errors: Vec<&str> = t
        .events
        .iter()
        .filter_map(|e| match e {
            TraceLowLevelEvent::Event(ev) if ev.kind == EventLogKind::Error => {
                Some(ev.content.as_str())
            }
            _ => None,
        })
        .collect();
    assert_eq!(errors.len(), 1, "expected exactly one error event, got {errors:?}");
}

#[test]
fn every_fixture_traces_without_panicking() {
    let root = workspace_root();
    if locate_nargo("every_fixture_traces_without_panicking").is_none() {
        return;
    }
    let mut names: Vec<String> = std::fs::read_dir(root.join("test_programs/trace"))
        .expect("test_programs/trace")
        .filter_map(|e| e.ok().map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect();
    names.sort();
    assert!(names.len() >= 20, "expected the full fixture set, found {}", names.len());

    for name in names {
        let Some((artifact, inputs)) =
            debug_artifact_for("every_fixture_traces_without_panicking", &name)
        else {
            continue;
        };
        let t = trace_artifact(&artifact, &inputs, false)
            .unwrap_or_else(|e| panic!("tracing {name}: {e}"));
        assert!(steps(&t) > 0, "{name}: produced no steps");
        assert!(!t.paths.is_empty(), "{name}: registered no paths");
    }
}

/// What `ct_trace` answers is a `.ct` CTFS container, and it carries the
/// recording: decoded by the trace-format reader it has the step and call
/// counts the native container reports for the same fixture, and the result
/// document carries the source text beside it and no event list.
#[test]
fn the_result_is_a_ct_container_carrying_the_recording() {
    use base64::Engine as _;
    for &(fixture, want_steps, want_calls, _want_paths, _want_io) in NATIVE_COUNTS {
        let Some((artifact, inputs)) =
            debug_artifact_for("the_result_is_a_ct_container_carrying_the_recording", fixture)
        else {
            return;
        };
        let result = noir_tracer_wasm::trace_to_result(&artifact, &inputs, false)
            .unwrap_or_else(|e| panic!("tracing {fixture}: {e}"));
        assert_eq!(result.steps, want_steps, "{fixture}: steps");
        assert_eq!(result.calls, want_calls, "{fixture}: calls");
        assert_eq!(result.source_views.len(), result.paths.len(), "{fixture}: sources");

        let document = serde_json::to_value(&result).unwrap();
        assert!(document.get("events").is_none(), "{fixture}: no event list in the result");

        let bytes = base64::engine::general_purpose::STANDARD
            .decode(&result.container)
            .expect("the container is base64");
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(format!("{fixture}.ct"));
        std::fs::write(&path, &bytes).unwrap();
        let events = codetracer_trace_reader::ctfs_reader::read_trace_from_ctfs(&path)
            .unwrap_or_else(|e| panic!("{fixture}: the container does not read back: {e}"));
        let decoded_steps =
            events.iter().filter(|e| matches!(e, TraceLowLevelEvent::Step(_))).count();
        let decoded_calls =
            events.iter().filter(|e| matches!(e, TraceLowLevelEvent::Call(_))).count();
        assert_eq!(decoded_steps, want_steps, "{fixture}: steps in the container");
        // The decoded stream includes the `<toplevel>` root call.
        assert_eq!(decoded_calls, want_calls + 1, "{fixture}: calls in the container");
    }
}

/// One decoded event of a container, with every id resolved to its name, so two
/// containers can be compared even if they numbered things differently.
#[derive(Debug, PartialEq)]
enum Resolved {
    /// A call: the function and its arguments as `(name, value)`.
    Call(String, Vec<(String, String)>),
    /// A step: its line and the variables it carries as `(name, value)`.
    Step(i64, Vec<(String, String)>),
}

/// The calls and steps of the container at `path`, ids resolved. A `Value`
/// belongs to the `Step` it follows, which is how the reader hands them back.
fn resolved_calls_and_steps(path: &std::path::Path) -> Vec<Resolved> {
    let events = codetracer_trace_reader::ctfs_reader::read_trace_from_ctfs(path)
        .unwrap_or_else(|e| panic!("{} does not read back: {e}", path.display()));
    let functions: Vec<String> = events
        .iter()
        .filter_map(|e| match e {
            TraceLowLevelEvent::Function(f) => Some(f.name.clone()),
            _ => None,
        })
        .collect();
    let variables: Vec<String> = events
        .iter()
        .filter_map(|e| match e {
            TraceLowLevelEvent::VariableName(name) => Some(name.clone()),
            _ => None,
        })
        .collect();
    let named = |v: &codetracer_trace_types::FullValueRecord| {
        (variables[v.variable_id.0].clone(), format!("{:?}", v.value))
    };
    let mut out = Vec::new();
    for event in &events {
        match event {
            TraceLowLevelEvent::Call(call) => out.push(Resolved::Call(
                functions[call.function_id.0].clone(),
                call.args.iter().map(named).collect(),
            )),
            TraceLowLevelEvent::Step(step) => out.push(Resolved::Step(step.line.0, Vec::new())),
            TraceLowLevelEvent::Value(value) => match out.last_mut() {
                Some(Resolved::Step(_, vars)) => vars.push(named(value)),
                other => panic!("a Value that follows no step, after {other:?}"),
            },
            _ => {}
        }
    }
    out
}

/// Each call argument lands on the call record AND on the callee's first step —
/// never on the caller's step — in the container the in-memory path produces,
/// exactly as in the native one.
///
/// The format registers every call argument twice: on the call record, and as a
/// variable of the callee's next step (`codetracer-trace-format-spec/
/// trace-events.md` §"Recorder Integration — Staging Values"; the Nim writer's
/// `TraceWriter::arg` does both). A `Value` belongs to the step that is open when
/// it arrives, so where `MemorySink::register_call` puts the argument values
/// relative to the `Call` decides which step they decode under. In front of the
/// `Call` they decode under the caller's last step: `<toplevel>`'s entry step
/// then carries `main`'s parameters, and `main`'s step a second `x`, which is
/// `foo`'s.
///
/// `a_2_function_calls` is the fixture because its calls nest (`main` -> `foo`
/// -> `bar`, twice) with parameter names that collide with the caller's. The
/// comparison is against the native container `nargo trace` wrote for the same
/// fixture, both read back by the same reader with every id resolved to its
/// name: the container is what a viewer is given, and the native one is the
/// reference this crate's other tests already measure against.
#[test]
fn call_arguments_land_on_the_call_and_the_callees_first_step() {
    use base64::Engine as _;
    let test_name = "call_arguments_land_on_the_call_and_the_callees_first_step";
    let fixture = "a_2_function_calls";
    let Some((artifact, inputs)) = debug_artifact_for(test_name, fixture) else {
        return;
    };
    // `debug_artifact_for` ran `nargo trace --out-dir` into this directory.
    let native = std::env::temp_dir()
        .join(format!("noir_tracer_wasm_{test_name}_{fixture}"))
        .join(format!("{fixture}.ct"));

    let result =
        noir_tracer_wasm::trace_to_result(&artifact, &inputs, false).expect("tracing the fixture");
    let bytes = base64::engine::general_purpose::STANDARD
        .decode(&result.container)
        .expect("the container is base64");
    let dir = tempfile::tempdir().unwrap();
    let in_memory = dir.path().join(format!("{fixture}.ct"));
    std::fs::write(&in_memory, &bytes).unwrap();

    let want = resolved_calls_and_steps(&native);
    let got = resolved_calls_and_steps(&in_memory);

    // Not vacuous: the reference itself carries the arguments, on the calls and
    // on the callees' first steps, and nothing on `<toplevel>`'s entry step.
    let calls: Vec<(&str, Vec<&str>)> = want
        .iter()
        .filter_map(|r| match r {
            Resolved::Call(f, args) => {
                Some((f.as_str(), args.iter().map(|(n, _)| n.as_str()).collect()))
            }
            Resolved::Step(..) => None,
        })
        .collect();
    assert_eq!(
        calls,
        vec![
            ("<toplevel>", vec![]),
            ("main", vec!["x", "y"]),
            ("foo", vec!["x"]),
            ("bar", vec!["y"]),
            ("foo", vec!["x"]),
            ("bar", vec!["y"]),
        ]
    );
    assert_eq!(want[1], Resolved::Step(1, vec![]), "the entry step carries nothing");
    let Resolved::Call(_, main_args) = &want[2] else {
        panic!("main's call follows the entry step")
    };
    assert_eq!(want[3], Resolved::Step(9, main_args.clone()), "main's first step carries its args");

    assert_eq!(got, want, "the in-memory container must decode as the native one does");
}
