/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:33:39 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.OddTwist

/-! # The central charge of a fermionic four-dimensional category -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000
variable {X : Witt.Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
local notation "L" => SimpleClass X.C
local notation "u" => fusionUnitClass (C := X.C) ℂ
local notation "t" => twistScalar ℂ r
local notation "w" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i) ^ 2)

private theorem nonpointed_twist (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) (f a : L)
    (hf : IsFermion f.rep) (au : a ≠ u) (af : a ≠ f) : t a ^ 16 = 1 := by
  have fu : f ≠ u := fun e => hf.ne_unit ⟨eqToIso (congrArg SimpleClass.rep e) ≪≫
    fusionUnitClassRepIso ℂ⟩
  have s : Finset.univ.erase a = ({f,u} : Finset L) := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.subset_iff, ne_comm.mp au, ne_comm.mp af]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      FusionGrading.rank_of_four_nonpointed dim np]
    simp [fu]
  have ui : IsTensorInvertible (u).rep :=
    isTensorInvertible_unit.of_iso (fusionUnitClassRepIso ℂ).symm
  have mass : ∑ i ∈ Finset.univ.erase a, w i = 2 := by
    rw [s, Finset.sum_pair fu]
    rw [fusionFPDim_rep_of_invertible ℂ f hf.invertible,
      fusionFPDim_rep_of_invertible ℂ u ui]
    norm_num
  have total : ∑ i, w i = 4 :=
    (fusionGlobalFPDim_numbering ℂ (Equiv.refl L)).symm.trans dim
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), mass] at total
  have sq : fusionFPDim ℂ a.rep ^ 2 = 2 := by linarith
  have h : IsNearIntegralAt ℂ a := by
    refine ⟨ClosedSimpleClasses.invertibles ℂ X.C, fun i => ?_⟩
    change IsTensorInvertible i.rep ↔ i ≠ a
    constructor
    · rintro inv rfl
      rw [fusionFPDim_rep_of_invertible ℂ i inv] at sq
      norm_num at sq
    intro ne
    have e : i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩
    rw [s, Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with rfl | rfl
    · exact hf.invertible
    · exact ui
  apply h.twist_pow_sixteen r
  have q := h.quadratic
  rw [sq, mass] at q
  have zero : (fusionMultiplicity ℂ a.rep a.rep a.rep : ℝ) * fusionFPDim ℂ a.rep = 0 := by
    linarith
  exact_mod_cast (mul_eq_zero.mp zero).resolve_right (fusionFPDim_rep_pos ℂ a).ne'

theorem charge_bound (hr : PositiveRibbon r) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (h : X.HasFermion) : multiplicativeCentralCharge r ^ 16 = 1 := by
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  obtain ⟨V,hV⟩ := h
  let := hV.simple
  let f := SimpleClass.of V
  have hf : IsFermion f.rep := transport hV (SimpleClass.repOfIso V)
  obtain ⟨a,au,af,eq⟩ := off_lines (X := X) hr dim f hf
  rw [← eq]
  by_cases pt : IsPointedTensorCategory (C := X.C)
  · have card : Nat.card (Skeleton X.C)ˣ = 4 := by
      rw [← Nat.card_congr (simpleClassEquivTensorUnits pt), Nat.card_eq_fintype_card]
      exact_mod_cast (((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans dim)
    have power := pow_card_eq_one' (x := simpleClassEquivTensorUnits pt a)
    rw [card, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at power
    have e := twist_eighth_of_fourth hr a (pt _ inferInstance) power
    rw [show 16 = 8 * 2 from rfl, pow_mul, e, one_pow]
  exact nonpointed_twist (X := X) (r := r) dim pt f a hf au af

end CatLib.Fermionic
