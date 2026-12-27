/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:21:14 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralForm.LinkingPairing

/-! # The self-pairing on elements killed by two

A presentation matrix detects a nontrivial self-pairing on the two-torsion
by a quadratic value congruent to two modulo four.
-/

@[expose] public section
namespace Matrix
open scoped Matrix

variable {ι H : Type*} [Fintype ι] [AddCommGroup H] {A : Matrix ι ι ℤ}
    {φ : (ι → ℤ) →+ H}
    {l : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ)}

private theorem self_pairing_eq_zero_iff (hl : A.PresentsLinkingPairing φ l)
    (a : AddCommGroup.torsion H) (x w : ι → ℤ)
    (hx : φ x = a) (hw : A *ᵥ w = (2 : ℤ) • x) :
    l a a = 0 ↔ (4 : ℤ) ∣ w ⬝ᵥ (A *ᵥ w) := by
  rw [hl a a x x w 2 hx hx two_ne_zero hw, hw, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w x, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_one, eq_div_iff (Int.cast_ne_zero.mpr two_ne_zero)] at hn
    have hn' : n * 2 = -(x ⬝ᵥ w) := by exact_mod_cast hn
    omega
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [zsmul_one, eq_div_iff (Int.cast_ne_zero.mpr two_ne_zero)]
    exact_mod_cast (show -n * 2 = -(x ⬝ᵥ w) by omega)

/-- The divisibility test for a nontrivial self-pairing on two-torsion. -/
theorem PresentsLinkingPairing.exists_nonzero_self_iff (hl : A.PresentsLinkingPairing φ l)
    (h : A.Presents φ) :
    (∃ a : AddCommGroup.torsion H, (2 : ℤ) • a = 0 ∧ l a a ≠ 0) ↔
      ∃ w : ι → ℤ, (∀ i, (2 : ℤ) ∣ (A *ᵥ w) i) ∧ ¬ (4 : ℤ) ∣ w ⬝ᵥ (A *ᵥ w) := by
  constructor
  · rintro ⟨a, ha, hne⟩
    obtain ⟨x, hx⟩ := h.surjective a
    have hz : (2 : ℤ) • (a : H) = 0 := congrArg Subtype.val ha
    obtain ⟨w, hw⟩ := (h.ker ((2 : ℤ) • x)).mp (by rw [map_zsmul, hx, hz])
    exact ⟨w, fun i => ⟨x i, by rw [hw]; rfl⟩,
      mt (self_pairing_eq_zero_iff hl a x w hx hw).mpr hne⟩
  · rintro ⟨w, he, hn⟩
    choose x hx using he
    have hw : A *ᵥ w = (2 : ℤ) • x := funext hx
    have hz : (2 : ℤ) • φ x = 0 := by
      rw [← map_zsmul]
      exact (h.ker _).mpr ⟨w, hw⟩
    let a : AddCommGroup.torsion H :=
      ⟨φ x, isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨2, two_ne_zero, hz⟩⟩
    exact ⟨a, Subtype.ext hz, mt (self_pairing_eq_zero_iff hl a x w rfl hw).mp hn⟩

end Matrix
