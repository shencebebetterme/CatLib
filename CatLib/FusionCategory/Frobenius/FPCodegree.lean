/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:50:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Formal codegree of the Frobenius–Perron character

The dual-pair formula computes the positive character's codegree directly.
The original `fp_codegree` theorem is due to Ce Shen, from
`CatLib.FusionCategory.Frobenius.VacuumSize`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CharacterProjector

/-- Formal codegrees commute with change of the character's coefficient field. -/
theorem CharacterProjector.dualCodegree_comp {k l : Type*} [Field k] [Field l]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [Fintype (SimpleClass C)] (f : k →+* l) (χ : GrothendieckRing C →+* k) :
    dualCodegree (f.comp χ) = f (dualCodegree χ) := by
  simp [dualCodegree]

namespace Frobenius.Tower.OrbitDegree

/-- The Frobenius–Perron character has formal codegree the global FP dimension. -/
theorem fp_codegree {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    dualCodegree (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)) =
      (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  rw [dualCodegree_comp]
  simp [dualCodegree,fusionFPDim_dual_rep,fusionGlobalFPDim_eq_sum,sq]

end Frobenius.Tower.OrbitDegree
end CatLib
