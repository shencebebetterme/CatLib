/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:17:57 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.FourTerms
public import CatLib.NumberTheory.SmallHouse.NinthRoot

/-! # Real projections in a short two-pair expansion -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n p : ℕ} {u v a b : ℂ}

theorem Modes.high (h : Modes p u v) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (bound : ∀ k < p, k ≠ 0 → |tone u a k + tone v b k| ≤ 76/33) :
    3417/1000 < |2*a.re + 2*b.re| := by
  by_contra! cap
  have big : (11:ℝ) ≤ p := by exact_mod_cast h.large
  have upper := omitted (t := 3417/1000) (fun k => tone u a k + tone v b k) h.prime.pos bound
    (by simpa [tone] using cap) (by norm_num)
  rw [h.second ha hb] at upper
  linarith [h.fourth_lb ha hb (.inl rfl)]

private theorem phase (pos : 0 < n) (mem : a ∈ R n) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (high : ∀ σ : Aut, 3417/1000 < |2*(σ a).re + 2*(σ b).re|) :
    (2*a.re)^2 = 3 ∨ (2*a.re)^2 = 4 := by
  let t := (a + conj a)^2
  have m : t ∈ R n := pow_mem (add_mem mem (conj_mem mem)) 2
  have cast (σ : Aut) : σ t = (((2*(σ a).re)^2:ℝ):ℂ) := by
    unfold t
    rw [map_pow,map_add,← conj_comm pos mem σ,Complex.ofReal_pow]
    congr 1
    apply Complex.ext <;> simp [two_mul]
  have l (σ : Aut) : 2 < (2*(σ a).re)^2 := by
    have h := high σ
    have bb := abs_le.mp ((Complex.abs_re_le_norm (σ b)).trans_eq (torsion_norm hb σ))
    rcases le_abs.mp h.le with h|h
    · nlinarith [show 1417/1000 ≤ 2*(σ a).re by linarith]
    · nlinarith [show 2*(σ a).re ≤ -(1417/1000) by linarith]
  have u (σ : Aut) : (2*(σ a).re)^2 ≤ 4 := by
    nlinarith [sq_coords (torsion_norm ha σ),sq_nonneg (σ a).im]
  have eq : t = 3 ∨ t = 4 := by
    by_cases one : t = 3
    · exact .inl one
    obtain ⟨σ,h⟩ := large_embedding pos (sub_mem m (by simp : (3:ℂ) ∈ R n)) (sub_ne_zero.mpr one)
    rw [map_sub,map_ofNat,cast,← Complex.ofReal_ofNat (n := 3),← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs] at h
    have e : (2*(σ a).re)^2 = 4 := by rcases le_abs.mp h with h|h <;> linarith [l σ,u σ]
    right
    apply σ.injective
    rw [cast,e,map_ofNat,Complex.ofReal_ofNat]
  have c : t = (((2*a.re)^2:ℝ):ℂ) := cast (AlgEquiv.refl)
  rw [c] at eq
  exact_mod_cast eq

theorem phases_match (pos : 0 < n) (ma : a ∈ R n) (mb : b ∈ R n)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (high : ∀ σ : Aut, 3417/1000 < |2*(σ a).re + 2*(σ b).re|) :
    ((2*a.re)^2 = 3 ∧ (2*b.re)^2 = 3) ∨ ((2*a.re)^2 = 4 ∧ (2*b.re)^2 = 4) := by
  have r := phase pos ma ha hb high
  have s := phase pos mb hb ha (fun σ => by rw [add_comm]; exact high σ)
  let d := (a+conj a)*(b+conj b)
  have cast (σ : Aut) : σ d = ((2*(σ a).re * (2*(σ b).re):ℝ):ℂ) := by
    unfold d
    rw [map_mul,map_add,map_add,← conj_comm pos ma σ,← conj_comm pos mb σ,Complex.ofReal_mul]
    congr 1 <;> apply Complex.ext <;> simp <;> ring
  have pd (σ : Aut) : 0 < (σ d).re := by
    rw [cast,Complex.ofReal_re]
    have l := high σ
    have qa := abs_le.mp ((Complex.abs_re_le_norm (σ a)).trans_eq (torsion_norm ha σ))
    have qb := abs_le.mp ((Complex.abs_re_le_norm (σ b)).trans_eq (torsion_norm hb σ))
    rcases le_abs.mp l.le with e|e
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have eq : d = ((2*a.re * (2*b.re):ℝ):ℂ) := cast (AlgEquiv.refl)
  have no : d^2 ≠ 12 := by
    intro h
    have dm : d ∈ R n := mul_mem (add_mem ma (conj_mem ma)) (add_mem mb (conj_mem mb))
    obtain ⟨k,hk⟩ := integer_of_fixed_complex (integral pos dm) fun σ => by
      have e : σ d ^2 = d^2 := by rw [← map_pow,h,map_ofNat]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with l|l
      · exact l
      have q := pd σ
      rw [l,Complex.neg_re] at q
      linarith [show 0 < d.re from pd (AlgEquiv.refl)]
    have k2 : k^2 = 12 := by rw [← hk] at h; exact_mod_cast h
    exact (by decide +kernel : ¬ IsSquare (12:ℤ)) ⟨k,by rw [← sq,k2]⟩
  have diff : (2*a.re)^2*(2*b.re)^2 ≠ 12 := by
    rw [eq,← Complex.ofReal_pow] at no
    rw [← mul_pow]
    exact_mod_cast no
  rcases r with r|r <;> rcases s with s|s
  · exact .inl ⟨r,s⟩
  · exact (diff (by rw [r,s]; norm_num)).elim
  · exact (diff (by rw [r,s]; norm_num)).elim
  · exact .inr ⟨r,s⟩

end CatLib.CyclotomicMean.Harmonic
