/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:56:46 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Bialgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # The associated graded Hopf algebra

The convolution inverse equations pass to the diagonal blocks. No
finite-dimensionality or bijectivity hypothesis on the antipode is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open TensorProduct DirectSum Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  (p : SplitGrading k A)
local notation "S" => antipode k (A := A)

/-- The last condition for a Hopf filtration, in addition to the algebra
and coalgebra conditions, is stability under the antipode. -/
class IsFilteredAntipode : Prop where
  antipode_filtered : p.Filtered p (S)

theorem antipode_filtered [p.IsFilteredAntipode] : p.Filtered p (S) := IsFilteredAntipode.antipode_filtered

variable [p.IsFilteredAlgebra]

theorem unit_homogeneous : (scalar k).Homogeneous p (Algebra.linearMap k A) := by
  intro n x hx
  by_cases h : n = 0
  · subst n
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ p.one_mem
  · rw [scalar_eq_zero h hx, map_zero]
    exact Submodule.zero_mem _

theorem linearMap_eq : Algebra.linearMap k p.Graded =
    (show k →ₗ[k] p.Graded from Algebra.linearMap k A) := by
  refine LinearMap.ext fun r => ?_
  change r • (1 : A) = algebraMap k A r
  rw [Algebra.algebraMap_eq_smul_one]

variable [p.IsFilteredCoalgebra] [p.IsFilteredAntipode]

theorem antipode_left :
    p.product ∘ₗ (p.gr p (S)).rTensor A ∘ₗ p.coproduct =
      Algebra.linearMap k A ∘ₗ p.augmentation := by
  have h : (p.tensor p).Filtered (p.tensor p) ((S).rTensor A) :=
    tensor_filtered _ _ _ _ p.antipode_filtered p.filtered_id
  have hh := congrArg (p.gr p) (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := A))
  rw [gr_comp _ _ _ (h.comp p.comul_filtered) p.mul_filtered,
    gr_comp _ _ _ p.comul_filtered h, gr_rTensor _ _ _ p.antipode_filtered,
    gr_comp _ _ _ p.counit_filtered (filtered_of_homogeneous _ _ p.unit_homogeneous),
    gr_eq_of_homogeneous _ _ p.unit_homogeneous] at hh
  exact hh

theorem antipode_right :
    p.product ∘ₗ (p.gr p (S)).lTensor A ∘ₗ p.coproduct =
      Algebra.linearMap k A ∘ₗ p.augmentation := by
  have h : (p.tensor p).Filtered (p.tensor p) ((S).lTensor A) :=
    tensor_filtered _ _ _ _ p.filtered_id p.antipode_filtered
  have hh := congrArg (p.gr p) (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := A))
  rw [gr_comp _ _ _ (h.comp p.comul_filtered) p.mul_filtered,
    gr_comp _ _ _ p.comul_filtered h, gr_lTensor _ _ _ p.antipode_filtered,
    gr_comp _ _ _ p.counit_filtered (filtered_of_homogeneous _ _ p.unit_homogeneous),
    gr_eq_of_homogeneous _ _ p.unit_homogeneous] at hh
  exact hh

instance gradedHopfAlgebra : HopfAlgebra k p.Graded where
  antipode := p.gr p (S)
  mul_antipode_rTensor_comul := by rw [p.mul'_eq, p.linearMap_eq]; exact p.antipode_left
  mul_antipode_lTensor_comul := by rw [p.mul'_eq, p.linearMap_eq]; exact p.antipode_right

end CatLib.SplitGrading
