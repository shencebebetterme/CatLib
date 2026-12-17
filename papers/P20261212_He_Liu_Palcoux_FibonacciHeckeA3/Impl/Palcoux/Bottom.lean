/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.BottomMass

/-! # The residual ten twists from the first three indicators -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Modal
open scoped Classical goldenRatio ComplexConjugate
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {L : Type*} [Fintype L] (d : Modal L)
local notation "r" => (2*(φ : ℂ)-1)

private theorem cube (v W : ℂ) (period : v^3 = 1) (bound : ‖W‖ ≤ 10)
    (eq : W = r*(3*v-5)) : W = -2*r := by
  by_cases h : v = 1
  · rw [eq,h]; ring
  have q : 1 + v + v^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination period
  have cn : v^2 = conj v := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one period (by decide))]
    exact eq_inv_of_mul_eq_one_left (by linear_combination period)
  rw [cn] at q
  have re := congrArg Complex.re q
  simp only [Complex.add_re,Complex.one_re,Complex.conj_re,Complex.zero_re] at re
  have low := (abs_le.mp ((Complex.abs_re_le_norm W).trans bound)).1
  rw [eq,Complex.mul_re] at low
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im,show Complex.re 2 = 2 by norm_num,
    show Complex.re 3 = 3 by norm_num,show Complex.re 5 = 5 by norm_num,
    show Complex.im 2 = 0 by norm_num,show Complex.im 3 = 0 by norm_num,
    show Complex.im 5 = 0 by norm_num,zero_mul,mul_zero,add_zero,sub_zero] at low
  have lb : 2*φ - 1 > 2 := by nlinarith [Real.one_lt_goldenRatio,Real.goldenRatio_sq]
  nlinarith [congrArg (fun x => (2*φ-1)*x) re]

theorem bottom (z : ℂ) (prim : IsPrimitiveRoot z 60)
    (emb : (φ : ℂ) = 1+z^12+z^48)
    (c : d.count 10 + 9*d.count 11 = 10)
    (null : ∀ k : Kind, 12 ≤ k → d.count k = 0)
    (bi : ∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 3 → d.phase 5 n = if n = 2 then -4 else 0)
    (a : ℕ) (ha : a = 12 ∨ a = 24)
    (ac : ∀ n : ℕ, n = 1 ∨ n = 2 ∨ n = 3 →
      d.phase 6 n = d.phase 7 n ∧ d.phase 8 n = d.phase 9 n ∧
      d.phase 6 n + d.phase 8 n = 0 ∧ d.phase 8 n = z^(a*n) + z^((60-a)*n)) :
    a = 24 ∧ d.count 11 = 0 ∧ d.count 10 = 10 ∧
      ∃ e : Fin 10 ≃ ↥(d.fiber 10), ∀ i, d.t (e i) = z ^ twistExponent (Fin.natAdd 19 i) := by
  have sq : r^2 = 5 := by linear_combination 4 * phi_sq
  have p : z^12 + z^48 = (φ : ℂ) - 1 := by linear_combination -emb
  have q : z^24 + z^36 = -(φ : ℂ) := by
    have u : IsPrimitiveRoot (z^12) 5 := prim.pow (by decide) rfl
    have e := u.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ,← pow_mul] at e
    linear_combination emb + e
  have nu (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3) :
      60 * d.nu n = 60 + 8*r + 15*(if n = 2 then -4 else 0) +
        16*r*(z^(a*n) + z^((60-a)*n)) + 4*r*d.bottomPhase n := by
    obtain ⟨x,y,t,s⟩ := ac n hn
    rw [d.nu_eq null n x y t,bi n hn,s]
  have f := nu 1 (by decide)
  have n1 : d.nu 1 = 0 := by simpa [Modal.nu] using d.first 1
  rw [n1,ite_eq_right (by decide),Nat.mul_one,Nat.mul_one] at f
  have a24 : a = 24 := by
    rcases ha with h | h
    · rw [h,show (60:ℕ)-12=48 from rfl,p] at f
      have phase : d.bottomPhase 1 = -5*r := by
        apply mul_left_cancel₀ Last.radical_ne
        linear_combination -f / 4 + 3*sq
      have bound := d.bottom_bound c 1
      have low := (abs_le.mp ((Complex.abs_re_le_norm _).trans bound)).1
      rw [phase] at low
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,show Complex.re 2 = 2 by norm_num,
        show Complex.re 5 = 5 by norm_num,show Complex.im 5 = 0 by norm_num,
        Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,
        zero_mul,mul_zero,sub_zero] at low
      exfalso
      nlinarith [Real.one_lt_goldenRatio,Real.goldenRatio_sq]
    · exact h
  rw [a24,show (60:ℕ)-24=36 from rfl,q] at f
  have m1 : d.bottomPhase 1 = -r := by
    apply mul_left_cancel₀ Last.radical_ne
    linear_combination -f / 4 + 3*sq
  have m2 : d.bottomPhase 2 = r := by
    have h := nu 2 (by decide)
    have n2 : d.nu 2 = 1 := d.second 1
    rw [n2,ite_eq_left rfl,a24,
      pow_eq_pow_of_modEq (by decide : (60-24)*2 ≡ 12 [MOD 60]) prim.pow_eq_one,
      show 24*2=48 from rfl, add_comm (z^48) (z^12),p] at h
    apply mul_left_cancel₀ Last.radical_ne
    linear_combination -h / 4 - 3*sq
  have m3 : d.bottomPhase 3 = -2*r := by
    have h := nu 3 (by decide)
    rw [ite_eq_right (by decide),a24,
      pow_eq_pow_of_modEq (by decide : 24*3 ≡ 12 [MOD 60]) prim.pow_eq_one,
      pow_eq_pow_of_modEq (by decide : (60-24)*3 ≡ 48 [MOD 60]) prim.pow_eq_one,p] at h
    apply cube (d.nu 3) _ d.third (d.bottom_bound c 3)
    apply mul_left_cancel₀ Last.radical_ne
    linear_combination -h / 4 + (3-3*d.nu 3)*sq
  have g := d.no_g c m1
  have count : d.count 10 = 10 := by omega
  refine ⟨a24,g,count,?_⟩
  let t (i : ↥(d.fiber 10)) := d.t i
  have eq (n : ℕ) : ∑ i, t i ^ n = d.bottomPhase n := by
    rw [bottomPhase,d.phase_zero g,mul_zero,add_zero,phase]
    exact (Finset.sum_attach (d.fiber 10) (fun i => d.t i ^ n))
  obtain ⟨N,hn,root⟩ := d.finite
  refine Palcoux.last t z prim emb (by rw [Fintype.card_coe]; exact count)
    ⟨N,hn,fun i => root i⟩ d.bottom_gal ?_ ((eq 2).trans m2) ((eq 3).trans m3)
  simpa using (eq 1).trans m1

end CatLib.MoritaClassification.Palcoux.Modal
