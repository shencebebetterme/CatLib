/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:47:11 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Coordinates
public import CatLib.FusionCategory.LongoRehren.Frobenius
public import CatLib.TensorCategory.Condensation.SchurCanonical

/-! # Convolution on the diagonal endomorphisms
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory AdditiveEnvelope QuantumSchur Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

attribute [local instance] cstar
variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)
local notation "A" => diagonal R

theorem split_square (S X Y : C) [Simple S] [Simple X] [Simple Y] :
    split S X Y ≫ dagger (split S X Y) =
      ((fusionFPDim ℂ X : ℂ) * fusionFPDim ℂ Y / fusionFPDim ℂ S *
        (Module.finrank ℂ (S ⟶ X ⊗ Y) : ℂ)) • 𝟙 (line S) := by
  rw [split_dagger,split,Linear.smul_comp,Linear.comp_smul,kernel_mass,smul_smul,
    weight_square,smul_smul]

local notation "S" i => SimpleClass.rep (R i)
attribute [local instance] algebra

/-- A single product entry is the dimension ratio times the number of
orthogonal channels. -/
theorem convolution_entry (x y : I → ℂ) (k : I) :
    (coordinates R).eval.symm
      (convolution ((coordinates R).eval x) ((coordinates R).eval y)) k =
    ∑ i, ∑ j, x i * y j *
      ((fusionFPDim ℂ (S i) : ℂ) * fusionFPDim ℂ (S j) / fusionFPDim ℂ (S k) *
        (Module.finrank ℂ ((S k) ⟶ (S i) ⊗ (S j)) : ℂ)) := by
  rw [value,coordinates_eval,coordinates_eval,convolution,diag_tensor]
  change lineScalar (S k)
    ((dagger (dagger (delta R)) ≫ diag (A ⊗ A) _ ≫ dagger (delta R)) k k) = _
  rw [DaggerCategory.dagger_dagger,← assoc,Mat_.comp_apply,map_sum]
  erw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [comp_diag,Linear.smul_comp,map_smul]
  change (x i * y j) * lineScalar (S k)
    (split (S k) (S i) (S j) ≫ dagger (split (S k) (S i) (S j))) = _
  rw [split_square,lineScalar_id]

end CatLib.LongoRehren
