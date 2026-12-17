/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:51:23 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBInterpolation
public import CatLib.Modular.WZW.ReciprocalInterpolation

/-! # Interpolation using the additional spin row in type B

The half-letter sum for the omitted position is positive except at
the vacuum column at level two. In that boundary case the spin probe
is supported entirely at the vacuum, which eliminates the extra row.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Polynomial Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
local notation "T" => DynkinType.B n hn
local notation "κ" => DynkinType.shiftedLevel (T) k
local notation "J" => Fin (n+1)
local notation "A" => exterior hn hk
local notation "x" => missingCos hn k

theorem missingCos_sq (s : J) :
    ((x) s : ℂ)^2 = (missing hn k s + (missing hn k s)⁻¹) + 2 := by
  let θ := (↑(2*(n-s.val)+1 : ℕ) * Real.pi / ↑(2*(κ)) : ℝ)
  have he : missing hn k s = Complex.exp ((2 * (θ : ℂ)) * Complex.I) := by
    rw [missing,halfStep,← Complex.exp_nat_mul]
    congr 1
    unfold θ
    push_cast
    ring
  rw [missingCos,Complex.ofReal_mul,Complex.ofReal_cos,he]
  change (↑(2 : ℝ) * Complex.cos (θ : ℂ))^2 = _
  rw [Complex.ofReal_ofNat, mul_pow, Complex.cos_sq, Complex.cos, neg_mul,Complex.exp_neg]
  ring

include hk in
theorem missingCos_pos (s : J) (h : 2 < k ∨ s ≠ 0) : 0 < (x) s := by
  simp only [ne_eq,Fin.ext_iff,Fin.val_zero] at h
  have he : 2*(n-s.val)+1 < (κ) := by
    rw [DynkinType.shiftedLevel,DynkinType.dualCoxeter_B]
    omega
  have hp := (T).shiftedLevel_pos k
  rw [missingCos]
  refine mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨?_,?_⟩)
  · exact lt_of_lt_of_le (b := 0) (by have := Real.pi_pos; linarith) (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hg : ((2*(n-s.val)+1 : ℕ) : ℝ) < (↑(κ) : ℝ) := by exact_mod_cast he
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith [mul_lt_mul_of_pos_right hg Real.pi_pos]

theorem missingCos_zero (h : k = 2) : (x) 0 = 0 := by
  have hp := (T).shiftedLevel_pos k
  have he : 2*(n-(0 : J).val)+1 = (κ) := by
    rw [Fin.val_zero,DynkinType.shiftedLevel,DynkinType.dualCoxeter_B]
    omega
  rw [missingCos,he, Nat.cast_mul, Nat.cast_ofNat,
    show (↑(κ) : ℝ) * Real.pi / (2*↑(κ)) = Real.pi / 2 by field_simp,
    Real.cos_pi_div_two, mul_zero]

theorem elementary_cos_independent (r : ℕ) (R : Finset J) (hr : R.card ≤ r+1)
    (hR : 0 ∈ R) (f : J → ℂ)
    (h : ∀ m < r, ∑ j ∈ R, f j * elementary hn k ((A) j.val).val m = 0)
    (hs : ∑ j ∈ R, f j * ∏ i ∈ univ.erase j, ((x) i : ℂ) = 0) :
    ∀ j ∈ R, f j = 0 := by
  rcases hk.eq_or_lt with hk'|hk'
  · have hz : f 0 = 0 := by
      have hp : ∏ i ∈ univ.erase (0 : J), ((x) i : ℂ) ≠ 0 := by
        refine prod_ne_zero_iff.mpr fun i hi => ?_
        exact_mod_cast (missingCos_pos hn hk i (.inr (ne_of_mem_erase hi))).ne'
      rw [sum_eq_single_of_mem 0 hR] at hs
      · exact (mul_eq_zero.mp hs).resolve_right hp
      intro j _ hj
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩) (by
        rw [missingCos_zero hn hk'.symm,Complex.ofReal_zero]),mul_zero]
    have hcard : (R.erase 0).card ≤ r := by rw [card_erase_of_mem hR]; omega
    have he : ∀ j ∈ R.erase 0, f j = 0 := by
      refine elementary_independent hn hk r _ hcard f fun m hm => ?_
      have e := h m hm
      rw [← add_sum_erase _ _ hR, hz, zero_mul, zero_add] at e
      exact e
    intro j hj
    by_cases e : j = 0
    · exact e.symm ▸ hz
    exact he j (mem_erase.mpr ⟨e,hj⟩)
  have hp (i : J) := missingCos_pos hn hk i (.inl hk')
  have hnz (i : J) : ((x) i : ℂ) ≠ 0 := by exact_mod_cast (hp i).ne'
  refine VectorKernel.reciprocal_independent (x) _ (missing_sum_injective hn hk)
    (missingCos_sq hn) (fun j => elementary hn k ((A) j.val).val)
    (fun m => (poly hn k ((A) 0).val * quadratic (missing hn k 0)).coeff (m+1))
    (fun _ => elementary_zero _ _ _) (elementary_recurrence hn hk) r R hr (fun i _ => hp i) f h ?_
  have hprod : (∏ i, ((x) i : ℂ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hnz i
  apply mul_right_cancel₀ hprod
  rw [zero_mul,sum_mul,← hs]
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc, mul_assoc (f i),
    inv_mul_cancel₀ (hnz i),mul_one]

end CatLib.WZW.TypeB
