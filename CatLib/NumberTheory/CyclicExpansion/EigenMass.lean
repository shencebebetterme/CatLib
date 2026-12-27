/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CyclicExpansion.Extraction
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Eigenvalue multiplicities from the conjugate sums
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicExpansion
open scoped LaurentPolynomial
open Finset

set_option maxHeartbeats 950000 in
/-- If the values of a sequence with a cyclic expansion are, up to a fixed power of the root, sums
of at most `B * D` roots of unity divided by `D`, compatibly with all automorphisms of `ℂ`, then
all but `ε * D` of the absolute sum of the coefficients, times `D`, is carried by the summands `z`
with `z ^ N = A ^ ((e - k) * N)` for an exponent `e` of the polynomial, with `N` independent of
the level. -/
theorem exists_eigenMass {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) (k : ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ (m : ℕ) (z : Fin m → ℂ) (D : ℝ), 0 < D → (m : ℝ) ≤ B * D → (∀ i, IsOfFinOrder (z i)) →
        (∀ σ : ℂ ≃ₐ[ℚ] ℂ, t (2 * r) (Units.map (σ : ℂ →* ℂ) A) =
          ((Units.map (σ : ℂ →* ℂ) A ^ k : ℂˣ) : ℂ) * (∑ i, σ (z i)) / D) →
        ((∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)|) - ε) * D ≤
          Nat.card {i : Fin m // ∃ e ∈ P.coeff.support, z i ^ N =
              ((A ^ ((e - k) * N) : ℂˣ) : ℂ)} := by
  classical
  set S := P.coeff.support
  set ε' := ε / (2 * (S.card + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  choose p₁ hp₁ using fun l => exists_conjugateSum_approx h l hε'
  obtain ⟨C', hC'⟩ := exists_nat_gt (|B| / ε')
  set C := C' + 1
  set N := (2 * C).factorial with hNdef
  set L := ∑ l ∈ S, l.natAbs
  refine ⟨N, Nat.factorial_pos _, max (∑ l ∈ S, p₁ l) (2 * L * N + 1),
    fun r hr A hA m z D hD hm hz ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  set M := Nat.lcm (4 * r) (∏ i, orderOf (z i)) with hMdef
  have : NeZero M := ⟨Nat.lcm_ne_zero (by omega)
    (prod_ne_zero_iff.2 fun i _ => (hz i).orderOf_pos.ne')⟩
  have ha : IsPrimitiveRoot A (2 * (2 * r)) := by rwa [← mul_assoc]
  have hM : 4 * r ∣ M := Nat.dvd_lcm_left _ _
  have hzM : ∀ i, z i ^ M = 1 := fun i => orderOf_dvd_iff_pow_eq_one.1
    ((dvd_prod_of_mem (fun i => orderOf (z i)) (mem_univ i)).trans (Nat.dvd_lcm_right _ _))
  have haM : ∀ l : ℤ, ((A ^ l : ℂˣ) : ℂ) ^ M = 1 := fun l => by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast,
      (hA.pow_eq_one_iff_dvd M).2 hM, one_zpow, Units.val_one]
  have hΦ : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos M)
  have hconj : ∀ s : (ZMod M)ˣ, t (2 * r) (A ^ (s : ZMod M).val) * D =
      (((A ^ (s : ZMod M).val) ^ k : ℂˣ) : ℂ) * ∑ i, z i ^ (s : ZMod M).val := fun s => by
    obtain ⟨σ, hσ⟩ := CyclotomicProjection.power_automorphism (NeZero.pos M)
      (ZMod.val_coe_unit_coprime s).symm
    have hσA : Units.map (σ : ℂ →* ℂ) A = A ^ (s : ZMod M).val := by
      ext
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val]
      exact hσ _ (by simpa using haM 1)
    have h' := ht σ
    rw [hσA, eq_div_iff (by exact_mod_cast hD.ne'),
      sum_congr rfl fun i _ => hσ _ (hzM i)] at h'
    exact h'
  set Y : ℤ → Finset (Fin m) := fun l =>
    univ.filter fun i => z i ^ N = ((A ^ ((l - k) * N) : ℂˣ) : ℂ)
  have hY : ∀ l ∈ S, (|(P.coeff l : ℝ)| - 2 * ε') * D ≤ (Y l).card := by
    intro l hl
    have happ := hp₁ l (2 * r)
      (by have := single_le_sum (f := p₁) (fun _ _ => Nat.zero_le _) hl; omega)
      (even_two_mul r) A ha M (by rwa [← mul_assoc])
    have heq : ∑ i, conjugateSum M (z i * ((A ^ (k - l) : ℂˣ) : ℂ)) = (D : ℂ) *
        ∑ s : (ZMod M)ˣ, t (2 * r) (A ^ (s : ZMod M).val) *
          (((A ^ (-l)) ^ (s : ZMod M).val : ℂˣ) : ℂ) := by
      simp only [conjugateSum, mul_pow, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      have he : ((A ^ (k - l) : ℂˣ) : ℂ) ^ (s : ZMod M).val =
          (((A ^ (s : ZMod M).val) ^ k : ℂˣ) : ℂ) *
            (((A ^ (-l)) ^ (s : ZMod M).val : ℂˣ) : ℂ) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast A,
          ← zpow_natCast (A ^ (-l)), ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
        ring_nf
      rw [← sum_mul, he, ← mul_assoc, mul_comm (∑ i, z i ^ _), ← hconj]
      ring
    have hbound : ‖∑ i, conjugateSum M (z i * ((A ^ (k - l) : ℂˣ) : ℂ))‖ ≤
        (M.totient : ℝ) * ((Y l).card + ε' * D) := by
      refine (norm_sum_le_of_le _ (n := fun i => (M.totient : ℝ) *
        ((if i ∈ Y l then 1 else 0) + (C : ℝ)⁻¹)) fun i _ => ?_).trans ?_
      · obtain ⟨h1, h2⟩ := norm_conjugateSum_le
          (show (z i * ((A ^ (k - l) : ℂˣ) : ℂ)) ^ M = 1 by rw [mul_pow, hzM, haM, one_mul]) C
        split_ifs with hi
        · exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
            (le_add_of_nonneg_right (by positivity)))
        · rw [zero_add, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          refine h2 fun hpow => hi (mem_filter.2 ⟨mem_univ i, ?_⟩)
          rw [mul_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast (A ^ (k - l)), ← zpow_mul,
            ← neg_sub, neg_mul, zpow_neg, Units.val_inv_eq_inv_val] at hpow
          exact eq_of_div_eq_one (by rw [div_eq_mul_inv]; exact hpow)
      · rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · simp
        · rw [card_univ, mul_inv_le_iff₀ (by positivity), Fintype.card_fin]
          have hKB : |B| ≤ ε' * (C : ℝ) := by
            rw [div_lt_iff₀ hε'] at hC'
            simp only [C]
            push_cast
            nlinarith
          calc (m : ℝ) ≤ B * D := hm
            _ ≤ ε' * C * D := by gcongr; exact (le_abs_self B).trans hKB
            _ = _ := by ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD] at hbound
    have hlow := norm_sub_norm_le ((P.coeff l : ℂ) * M.totient)
      (∑ s : (ZMod M)ˣ, t (2 * r) (A ^ (s : ZMod M).val) *
        (((A ^ (-l)) ^ (s : ZMod M).val : ℂˣ) : ℂ))
    rw [norm_sub_rev, norm_mul, Complex.norm_intCast, Complex.norm_natCast] at hlow
    refine le_of_mul_le_mul_right ?_ hΦ
    nlinarith
  have hdisj : (S : Set ℤ).PairwiseDisjoint Y := by
    intro l hl l' hl' hne
    refine disjoint_left.2 fun i hi hi' => hne ?_
    have h := (mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2
    rw [Units.val_inj] at h
    have h' : A ^ ((l - l') * (N : ℤ)) = 1 := by
      rw [show (l - l') * (N : ℤ) = (l - k) * N - (l' - k) * N by ring, zpow_sub, h, mul_inv_cancel]
    rw [hA.zpow_eq_one_iff_dvd] at h'
    by_contra hne'
    have hpos : (l - l') * (N : ℤ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hne') (by exact_mod_cast Nat.factorial_ne_zero _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hpos) (Int.natAbs_dvd_natAbs.2 h')
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    have h3 : (l - l').natAbs * N ≤ 2 * L * N := Nat.mul_le_mul_right N (by
      have := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) (mem_coe.1 hl)
      have := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) (mem_coe.1 hl')
      omega)
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (univ.filter fun i => ∃ l ∈ S, z i ^ N = ((A ^ ((l - k) * N) : ℂˣ) : ℂ)) = S.biUnion Y by
      ext i; simp [Y], card_biUnion hdisj, Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum hY)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  gcongr
  rw [hε'def, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

end CatLib.CyclicExpansion
