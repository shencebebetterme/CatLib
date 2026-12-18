/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:16:49 +08:00
-/
module

public import CatLib.Modular.CategoricalVerlinde
public import CatLib.FusionCategory.Dimension.TransparentRow

/-! # The Müger center correction to row orthogonality -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

variable (r)

/-- The weighted sum detects exactly the transparent simple objects. -/
theorem weighted (i : L) :
    ∑ a : L, S i a * d a = if ∀ Y, Centralizes i.rep Y then d i * D else 0 := by
  split
  next h =>
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : S i a = d i * d a := r.sMatrix_of_centralizes ℂ i a (h a.rep)
    rw [e, mul_assoc, sq]
  next h =>
    have e : ∑ a : L, d a * (S i a / d i) = 0 :=
      ribbonRowSum_of_not_transparent (k := ℂ) r i h
    simp_rw [← mul_div_assoc, mul_comm (d _)] at e
    rw [← Finset.sum_div] at e
    exact (div_eq_zero_iff.mp e).resolve_right (ribbonSimpleDimension_ne_zero r i)

/-- The Gram matrix of the Hopf links in a premodular category.
Only the transparent constituents of the product with the dual contribute. -/
theorem gram (i j : L) :
    ∑ a : L, S i a * conj (S j a) =
      ∑ l : L, (fusionMultiplicity ℂ i.rep (fusionDualClass ℂ j).rep l.rep : ℂ) *
        (if ∀ Y, Centralizes l.rep Y then d l * D else 0) := by
  simp_rw [← weighted, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sMatrix_dual_left, sMatrix_swap r (fusionDualClass ℂ j), sMatrix_product]
  exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _

end CatLib.Fermionic
