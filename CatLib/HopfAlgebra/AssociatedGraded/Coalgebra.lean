/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:54:42 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Algebra
public import Mathlib.RingTheory.Coalgebra.Basic

/-! # The associated graded coalgebra

Coassociativity and both counitality diagrams pass to the associated
graded because all arrows in them preserve the filtration.
-/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open TensorProduct Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Coalgebra k V]
  (d : SplitGrading k V)
local notation "Δ" => comul (R := k) (A := V)
local notation "ε" => counit (R := k) (A := V)

/-- The coproduct for the filtration lands in the total filtration. -/
class IsFilteredCoalgebra : Prop where
  comul_filtered : d.Filtered (d.tensor d) (Δ)

theorem counit_filtered : d.Filtered (scalar k) (ε) := by
  intro n a _
  simp

def coproduct : V →ₗ[k] V ⊗[k] V := d.gr (d.tensor d) (Δ)
def augmentation : V →ₗ[k] k := d.gr (scalar k) (ε)

variable [d.IsFilteredCoalgebra]

theorem comul_filtered : d.Filtered (d.tensor d) (Δ) :=
  IsFilteredCoalgebra.comul_filtered

theorem coproduct_coassoc :
    (TensorProduct.assoc k V V V).toLinearMap ∘ₗ d.coproduct.rTensor V ∘ₗ d.coproduct =
      d.coproduct.lTensor V ∘ₗ d.coproduct := by
  have hr : (d.tensor d).Filtered ((d.tensor d).tensor d) ((Δ).rTensor V) :=
    tensor_filtered _ _ _ _ d.comul_filtered d.filtered_id
  have hl : (d.tensor d).Filtered (d.tensor (d.tensor d)) ((Δ).lTensor V) :=
    tensor_filtered _ _ _ _ d.filtered_id d.comul_filtered
  have ha := d.homogeneous_assoc d d
  have hh := congrArg (d.gr (d.tensor (d.tensor d))) (Coalgebra.coassoc (R := k) (A := V))
  rw [gr_comp _ _ _ (hr.comp d.comul_filtered) (filtered_of_homogeneous _ _ ha),
    gr_comp _ _ _ d.comul_filtered hr, gr_comp _ _ _ d.comul_filtered hl,
    gr_eq_of_homogeneous _ _ ha, gr_rTensor _ _ _ d.comul_filtered,
    gr_lTensor _ _ _ d.comul_filtered] at hh
  exact hh

theorem augmentation_left :
    d.augmentation.rTensor V ∘ₗ d.coproduct = TensorProduct.mk k k V 1 := by
  have h : (d.tensor d).Filtered ((scalar k).tensor d) ((ε).rTensor V) :=
    tensor_filtered _ _ _ _ d.counit_filtered d.filtered_id
  have hh := congrArg (d.gr ((scalar k).tensor d))
    (Coalgebra.rTensor_counit_comp_comul (R := k) (A := V))
  rw [gr_comp _ _ _ d.comul_filtered h, gr_rTensor _ _ _ d.counit_filtered,
    gr_eq_of_homogeneous _ _ d.homogeneous_one_left] at hh
  exact hh

theorem augmentation_right :
    d.augmentation.lTensor V ∘ₗ d.coproduct = (TensorProduct.mk k V k).flip 1 := by
  have h : (d.tensor d).Filtered (d.tensor (scalar k)) ((ε).lTensor V) :=
    tensor_filtered _ _ _ _ d.filtered_id d.counit_filtered
  have hh := congrArg (d.gr (d.tensor (scalar k)))
    (Coalgebra.lTensor_counit_comp_comul (R := k) (A := V))
  rw [gr_comp _ _ _ d.comul_filtered h, gr_lTensor _ _ _ d.counit_filtered,
    gr_eq_of_homogeneous _ _ d.homogeneous_one_right] at hh
  exact hh

instance gradedCoalgebra : Coalgebra k d.Graded where
  comul := d.coproduct
  counit := d.augmentation
  coassoc := d.coproduct_coassoc
  rTensor_counit_comp_comul := d.augmentation_left
  lTensor_counit_comp_comul := d.augmentation_right

omit [d.IsFilteredCoalgebra] in
theorem augmentation_of_zero {a : V} (ha : a ∈ d.part 0) : d.augmentation a = counit a := by
  rw [augmentation, gr_of_mem _ _ _ ha, proj_same _ (n := 0) (by simp)]

omit [d.IsFilteredCoalgebra] in
theorem augmentation_of_pos {i : ℕ} (hi : i ≠ 0) {a : V} (ha : a ∈ d.part i) :
    d.augmentation a = 0 :=
  scalar_eq_zero hi (d.gr_homogeneous (scalar k) (ε) _ _ ha)

theorem coproduct_of_zero {a : V} (ha : a ∈ d.part 0) : d.coproduct a = comul a := by
  have h := d.comul_filtered 0 a (d.le_stage le_rfl ha)
  rw [stage_zero] at h
  rw [coproduct, gr_of_mem _ _ _ ha, (d.tensor d).proj_same h]

end CatLib.SplitGrading
