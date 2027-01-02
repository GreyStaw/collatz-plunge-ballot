import Lake
open Lake DSL

package «lean_pxq_cycles» where
  version := v!"0.1.0"

@[default_target]
lean_lib «PxqCycles» where
  roots := #[`PxqCycles]
