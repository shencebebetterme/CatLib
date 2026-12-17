/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:11:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndexSpectrum
public import CatLib.NumberTheory.DNumberIdeal
public import CatLib.Modular.CyclotomicCheck

/-! # Cyclotomic divisors for Corollary 10.9

For an index x strictly between four and five, the d-number property forces
one of 4/x, 5/x, 6/x to be integral. In the odd-order case two geometric
sums remove the factor two from 10/x directly in the algebraic integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.IndexDivisors
open IntermediateField Polynomial
open scoped Classical IntermediateField
set_option maxHeartbeats 800000

private theorem root_aut {n : ℕ} (hn : 0 < n) {z w : ℂ}
    (h : IsPrimitiveRoot z n) (g : IsPrimitiveRoot w n) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = w := by
  have a := (h.isIntegral hn).tower_top (A := ℚ)
  let : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional a
  have e := (cyclotomic_eq_minpoly_rat h hn).symm.trans (cyclotomic_eq_minpoly_rat g hn)
  let y : {t // t ∈ (minpoly ℚ z).aroots ℂ} :=
    ⟨w, mem_aroots.mpr ⟨minpoly.ne_zero a, e ▸ minpoly.aeval ℚ w⟩⟩
  obtain ⟨σ, eq⟩ := extend_complex_embedding ℚ⟮z⟯ ((algHomAdjoinIntegralEquiv ℚ a).symm y)
  exact ⟨σ, (eq (AdjoinSimple.gen ℚ z)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen ℚ a y)⟩

private theorem odd_cancel {z x : ℂ} {n : ℕ} (hn : 0 < n) (h : IsPrimitiveRoot z n)
    (odd : Odd n) (nz : z ^ 3 ≠ 1) (e : x = 3 + z + z⁻¹)
    (ten : IsIntegral ℤ (10 / x)) : IsIntegral ℤ (5 / x) := by
  have iz := h.isIntegral hn
  have five : IsIntegral ℤ (5 : ℂ) := by exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℂ) 5)
  have step : IsIntegral ℤ ((z ^ 3 - 1) * 5 / x) := by
    have id : z ^ 3 - 1 = z * (z - 1) * (x - 2) := by
      rw [e]
      have zn := h.ne_zero hn.ne'
      field_simp
      ring
    by_cases hx : x = 0
    · rw [hx, div_zero]; exact isIntegral_zero
    rw [id, show z * (z - 1) * (x - 2) * 5 / x = z * (z - 1) * (5 - 10 / x) by
      field_simp; ring]
    exact (iz.mul (iz.sub isIntegral_one)).mul (five.sub ten)
  let w := z ^ 3
  have geom : ∑ i ∈ Finset.range n, w ^ i = 0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr nz)
    rw [geom_sum_mul, show w ^ n = 1 by unfold w; rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow],
      sub_self]
  have mult : IsIntegral ℤ ((n : ℂ) * 5 / x) := by
    have each (i : ℕ) : IsIntegral ℤ ((w ^ i - 1) * 5 / x) := by
      rw [← geom_sum_mul, mul_assoc, mul_div_assoc]
      exact (IsIntegral.sum _ (fun j _ => (iz.pow 3).pow j)).mul step
    have all : IsIntegral ℤ (∑ i ∈ Finset.range n, (w ^ i - 1) * 5 / x) :=
      IsIntegral.sum _ (fun i _ => each i)
    simp only [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, geom, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, zero_sub, neg_mul, neg_div] at all
    simpa only [neg_neg] using all.neg
  obtain ⟨m, hm⟩ := odd
  have v := mult.sub ((isIntegral_natCast (R := ℤ) (B := ℂ) m).mul ten)
  rw [hm] at v
  push_cast at v
  convert v using 1
  ring

theorem divisors {n : ℕ} (hn : 0 < n) {z x : ℂ} (h : IsPrimitiveRoot z n)
    (nz : z ^ 3 ≠ 1) (e : x = 3 + z + z⁻¹) (hx : x ≠ 0) (d : IsDNumber x) :
    IsIntegral ℤ (4 / x) ∨ IsIntegral ℤ (5 / x) ∨ IsIntegral ℤ (6 / x) := by
  have ratio (w : ℂ) (hw : IsPrimitiveRoot w n) : IsIntegral ℤ ((3 + w + w⁻¹) / x) := by
    obtain ⟨σ, hσ⟩ := root_aut hn h hw
    have a := ((isDNumber_iff_integral_ratios d.choose).mp d σ.symm).map
      (σ.toAlgHom.restrictScalars ℤ)
    change IsIntegral ℤ (σ (x / σ.symm x)) at a
    rw [map_div₀, AlgEquiv.apply_symm_apply, show σ x = 3 + w + w⁻¹ by rw [e]; simp [hσ, map_ofNat]] at a
    exact a
  have six : IsIntegral ℤ (6 : ℂ) := by exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℂ) 6)
  have zn := h.ne_zero hn.ne'
  rcases CyclotomicCheck.primitive_alternative hn h with a | a | a
  · have odd := Nat.coprime_two_left.mp ((h.pow_iff_coprime hn 2).mp a)
    have u := (ratio _ a).sub (d.choose.sub six)
    have eq : (3 + z ^ 2 + (z ^ 2)⁻¹) / x - (x - 6) = 10 / x := by
      rw [div_sub' hx]
      congr 1
      rw [e]
      field_simp
      ring
    exact .inr (.inl (odd_cancel hn h odd nz e (eq ▸ u)))
  · right; right
    have eq : (3 + -z + (-z)⁻¹) / x + 1 = 6 / x := by
      rw [div_add' _ _ _ hx]
      congr 1
      rw [e, inv_neg]
      ring
    exact eq ▸ (ratio _ a).add isIntegral_one
  left
  have eq : -((3 + -(z ^ 2) + (-(z ^ 2))⁻¹) / x) - (x - 6) = 4 / x := by
    rw [← neg_div, div_sub' hx]
    congr 1
    rw [e]
    field_simp
    ring
  exact eq ▸ (ratio _ a).neg.sub (d.choose.sub six)

end CatLib.Frobenius.IndexDivisors
