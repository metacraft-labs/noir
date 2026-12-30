//! The exit status of `nargo trace`, which records a program that fails up to its
//! failure. Whoever started it has only the status to know that the program
//! failed, so it is not 0; the recording is there all the same.

use assert_cmd::prelude::*;
use std::fs;
use std::process::Command;

struct Traced {
    status: Option<i32>,
    stdout: String,
    stderr: String,
    recording: u64,
}

fn trace(main_nr: &str, prover_toml: &str) -> Traced {
    let dir = assert_fs::TempDir::new().unwrap();
    let package = dir.path().join("package");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::write(
        package.join("Nargo.toml"),
        "[package]\nname = \"traced\"\ntype = \"bin\"\nauthors = [\"\"]\n\n[dependencies]\n",
    )
    .unwrap();
    fs::write(package.join("src").join("main.nr"), main_nr).unwrap();
    fs::write(package.join("Prover.toml"), prover_toml).unwrap();
    let out = dir.path().join("out");

    #[allow(deprecated)]
    let output = Command::cargo_bin("nargo")
        .unwrap()
        .arg("--program-dir")
        .arg(&package)
        .arg("trace")
        .arg("--out-dir")
        .arg(&out)
        .output()
        .unwrap();
    Traced {
        status: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        recording: fs::metadata(out.join("traced.ct")).map_or(0, |file| file.len()),
    }
}

const NOT_EQUAL: &str =
    "fn main(x: Field, y: pub Field) {\n    println(f\"x {x}\");\n    assert(x != y);\n}\n";

#[test]
fn a_program_that_runs_to_its_end_exits_with_0() {
    let traced = trace(NOT_EQUAL, "x = 0\ny = 1\n");
    assert_eq!(traced.status, Some(0), "{}", traced.stderr);
    assert!(traced.stdout.contains("Saved trace to"), "{}", traced.stdout);
    assert!(traced.recording > 0);
}

#[test]
fn a_failing_assert_is_recorded_and_exits_with_1() {
    let traced = trace(NOT_EQUAL, "x = 1\ny = 1\n");
    assert_eq!(traced.status, Some(1), "{}", traced.stderr);
    assert!(traced.stdout.contains("Saved trace to"), "{}", traced.stdout);
    assert!(traced.recording > 0);
    assert!(traced.stderr.contains("Failed "), "{}", traced.stderr);
}

#[test]
fn other_execution_errors_are_recorded_and_exit_with_1() {
    for (what, main_nr) in [
        (
            "an index out of bounds",
            "fn main(x: u32) -> pub u32 {\n    let a = [1, 2, 3];\n    a[x]\n}\n",
        ),
        ("an overflow", "fn main(x: u32) -> pub u32 {\n    x + 4294967295\n}\n"),
        ("a division by zero", "fn main(x: u32) -> pub u32 {\n    100 / (x - 7)\n}\n"),
    ] {
        let traced = trace(main_nr, "x = 7\n");
        assert_eq!(traced.status, Some(1), "{what}: {}", traced.stderr);
        assert!(traced.stdout.contains("Saved trace to"), "{what}: {}", traced.stdout);
        assert!(traced.recording > 0, "{what}");
        assert!(traced.stderr.contains("Failed "), "{what}: {}", traced.stderr);
    }
}
