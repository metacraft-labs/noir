## Reprobuild project file for the CodeTracer branch of this Noir fork.
##
## CodeTracer's GUI tests record Noir programs with the `nargo` built from a
## checkout of this repository at `../noir`, beside the CodeTracer checkout.
##
## This recipe builds nothing and declares only its package: that is what
## lets a consumer name it in `uses:` (by its directory name, `"noir"`) and
## lets `repro lock refresh` pin it in the consumer's `repro.lock`, which is
## the one record of which revision a workspace provisions. It declares no
## `uses:` of its own. `nargo` itself is still built with cargo.

import repro_project_dsl

package noir:
  defaultToolProvisioning "path"
