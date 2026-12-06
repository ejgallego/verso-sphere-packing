import Lake
open Lake DSL

require SpherePacking from "./Sphere-Packing-LaTeX-Reference"
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint.git" @ "1b9f303ce0bd8adcc3d092c35204ce528e2e0820"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.37.0-rc1"

package SpherePackingBlueprint where
  precompileModules := false
  leanOptions := #[
    ⟨`weak.verso.blueprint.project, "SpherePackingBlueprint"⟩,
    ⟨`experimental.module, true⟩,
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.hashCommand, false⟩,
    ⟨`weak.linter.mathlibStandardSet, false⟩,
    ⟨`weak.verso.blueprint.math.lint, true⟩,
    ⟨`weak.verso.blueprint.externalCode.strictResolve, true⟩,
    ⟨`weak.verso.code.warnLineLength, .ofNat 0⟩,
    ⟨`weak.linter.style.header, false⟩
  ]

@[default_target]
lean_lib SpherePackingBlueprint where
  roots := #[`SpherePackingBlueprint]

@[default_target]
lean_exe «blueprint-gen» where
  root := `SpherePackingBlueprintMain
  supportInterpreter := true
