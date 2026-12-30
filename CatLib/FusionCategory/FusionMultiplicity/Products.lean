/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Tensor
public import CatLib.FusionCategory.FusionChannels.Duality
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Multiplicities in tensor products of homogeneous lines

A morphism out of a degree-`c` line is determined by a single vector of degree
`c`. In the tensor product of the lines in degrees `a` and `b`, that fibre
has one independent generator for each allowed slot.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory CatLib
open CatLib.FusionChannels
open scoped TensorProduct
namespace CatLib.FusionMultiplicity

variable {I : Type z} {M : Type} {k : Type z} [Field k] [DecidableEq I]

/-- Evaluation on the homogeneous generator identifies maps from a line with the fibre. -/
def homFromLine (c : I) (X : GradedVec k I) : (GradedVec.line k c ⟶ X) ≃ₗ[k] Fiber X c where
  toFun f := component f c (lineOne c)
  invFun x := hom fun d ↦ if h : d = c then by
    subst d
    exact (LinearMap.proj ⟨rfl⟩).smulRight x
    else 0
  left_inv f := by
    apply from_line_ext
    simp only [component_hom]
    exact one_smul k _
  right_inv x := by
    simp only [component_hom]
    exact one_smul k _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map from a homogeneous line represented by a vector sends the line's
canonical generator to that vector. -/
theorem Rules.line_map {a : I} {X : GradedVec k I} (x : Fiber X a) :
    component ((homFromLine a X).symm x) a (lineOne a) = x :=
  (homFromLine a X).apply_symm_apply x

private theorem finrank_line (a b : I) :
    Module.finrank k (Fiber (GradedVec.line k a) b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simpa using (GradedVec.lineSelf k a).toLinearEquiv.finrank_eq
  · let : Subsingleton (Fiber (GradedVec.line k a) b) := GradedVec.line_off k h
    rw [ite_eq_right h, Module.finrank_zero_of_subsingleton]

namespace Rules
variable [Fintype I] [Fintype M] [DecidableEq M] (N : Rules I M)

/-- The line multiplicity is exactly the number of admissible multiplicity slots. -/
theorem line_multiplicity (a b c : I) :
    Module.finrank k (GradedVec.line k c ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b)) =
      Fintype.card (N.Slot a b c) := by
  rw [(homFromLine c _).finrank_eq]
  change Module.finrank k ((p : N.Inputs c) →
    Fiber (GradedVec.line k a) p.val.1 ⊗[k] Fiber (GradedVec.line k b) p.val.2.1) = _
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_tensorProduct, finrank_line]
  have count : ∀ p : N.Inputs c,
      (if a = p.val.1 then 1 else 0) * (if b = p.val.2.1 then 1 else 0) =
        (if p.val.1 = a ∧ p.val.2.1 = b then 1 else 0 : ℕ) := by
    intro p
    split_ifs <;> simp_all
  simp_rw [count]
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨⟨⟨a', b', i⟩, hi⟩, ha, hb⟩ ↦ ⟨i, ha ▸ hb ▸ hi⟩
      invFun := fun i ↦ ⟨⟨(a,b,i.val),i.property⟩,rfl,rfl⟩
      left_inv := by rintro ⟨⟨⟨_,_,i⟩,hi⟩,rfl,rfl⟩; rfl
      right_inv := fun _ ↦ rfl }

end Rules
end CatLib.FusionMultiplicity
