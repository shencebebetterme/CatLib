/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:17:33 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PivotalHeight
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Counting pivots from the marked group

If the sign is detected by one character, multiplying by this character
interchanges the two fibers of evaluation at the sign. If the abelianized
marked group also has the smallest order compatible with the height,
every slope has the same order.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory BalancedCover
set_option backward.isDefEq.respectTransparency false

private theorem card_detecting {H : Type*} [CommGroup H] [Finite H]
    {a : H} (ha : a ^ 2 = 1) (ψ : H →* ℂˣ) (hψ : ψ a = -1) :
    2 * Nat.card {χ : H →* ℂˣ // χ a = -1} = Nat.card H := by
  classical
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H ℂ).some
  let : Finite (H →* ℂˣ) := Finite.of_equiv H e.symm.toEquiv
  let S := fun χ : H →* ℂˣ => χ a = -1
  have minus : (1 : ℂˣ) ≠ -1 :=
    fun h => (by norm_num : (1 : ℂ) ≠ -1) (congrArg Units.val h)
  let t : {χ // S χ} ≃ {χ // ¬S χ} :=
    (Equiv.mulLeft ψ).subtypeEquiv fun χ => by
      change χ a = -1 ↔ ψ a * χ a ≠ -1
      rw [hψ]
      have hsq : (χ a : ℂ) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val,← map_pow,ha,map_one,Units.val_one]
      rcases sq_eq_one_iff.mp hsq with h|h
      · rw [show χ a = 1 from Units.ext h,mul_one]
        simp [minus]
      · rw [show χ a = -1 from Units.ext h]
        simp [minus]
  have count := Nat.card_congr ((Equiv.sumCompl S).trans e.toEquiv)
  rw [Nat.card_sum,← Nat.card_congr t,← two_mul] at count
  exact count

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- If a pivot exists, half the characters of the marked group give pivots. -/
theorem two_mul_card_pivotalStructure (p : PivotalStructure C) :
    2 * Nat.card (PivotalStructure C) = Nat.card (Abelianization (markedGroup C)) := by
  rw [Nat.card_congr (pivotCharacterEquiv C)]
  exact card_detecting (signMark_sq C) _ (pivotCharacterEquiv C p).2

/-- At the extremal marked-group size, all slopes have the minimum order. -/
theorem pivotalHeight_exact_order {r : ℕ} (h : pivotalHeight C = r)
    (card : Nat.card (Abelianization (markedGroup C)) = 2^(r+1)) :
    Nat.card (PivotalStructure C) = 2^r ∧
    ∀ p : PivotalStructure C, orderOf (pivotalSlopeAut ℂ p) = 2^r := by
  constructor
  · obtain ⟨p,_⟩ := (pivotalHeight_le_iff C r).mp h.le
    rw [← two_mul_card_pivotalStructure C p,pow_succ'] at card
    exact Nat.eq_of_mul_eq_mul_left (by decide) card
  · intro p
    rw [orderOf_pivotalSlopeAut]
    apply Nat.dvd_antisymm _ (pivotalHeight_dvd C h.ge p)
    rw [slopeOrder_dvd_iff,slope_pow_iff,← pow_succ',← card]
    intro x
    rw [← map_pow,pow_card_eq_one',map_one]

end CatLib
