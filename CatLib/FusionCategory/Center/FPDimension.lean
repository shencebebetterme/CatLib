/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:19:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Frobenius–Perron dimension of the Drinfeld center

Apply the central induction character formula to the dimension character.
The forgetful tensor functor preserves dimensions of individual objects.
See EGNO, *Tensor Categories*, Theorem 7.16.6.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

namespace FusionCenter
attribute [local instance] centerRigid

/-- Whenever the Drinfeld center is fusion, its FP dimension is the square of that of the base. -/
theorem globalFPDim_center_of_fusion [IsFusionCategory k (Center C)] :
    fusionGlobalFPDim (C := Center C) k = fusionGlobalFPDim (C := C) k ^ 2 := by
  let := FusionCategory.ofExisting k (Center C)
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let F := Center.forget C
  have dim (Z : Center C) : fusionFPDim k Z.1 = fusionFPDim k Z :=
    fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm) (Functor.Monoidal.εIso F).symm Z
  have h := center_globalDimension_square_over k (fusionFPCharacter (C := C) k)
    (fun i => by simp only [fusionFPCharacter_of]; exact fusionFPDim_dual_rep k i)
  simpa only [fusionGlobalFPDim_eq_sum, fusionFPCharacter_of, dim] using h

/-- In characteristic zero the FP dimension of the canonical fusion Drinfeld center
is the square of the FP dimension of the original fusion category. -/
theorem globalFPDim_center [CharZero k] :
    letI := fusionCategory_center k C
    fusionGlobalFPDim (C := Center C) k = fusionGlobalFPDim (C := C) k ^ 2 := by
  let := fusionCategory_center k C
  exact globalFPDim_center_of_fusion k

end FusionCenter
end CatLib
