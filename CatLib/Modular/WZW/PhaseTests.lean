/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:18:29 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeTests

/-! # Separating two consecutive eigenvalues on the unit circle

A Laurent polynomial of degrees −1 through 1 has a real value on
the unit circle. Its zeros bound a prescribed arc, and it is strictly
positive outside that arc. This detects coefficients of one sign even
if several points have the same eigenvalue.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def arc (l h : ℝ) (r : ℂ) : ℂ :=
  ↑(2 * Real.cos (l-h)) - Complex.exp (-(l+h : ℂ)*Complex.I)*r -
    Complex.exp ((l+h : ℂ)*Complex.I)*r⁻¹

theorem arc_exp (l h t : ℝ) :
    arc l h (Complex.exp (2 * t * Complex.I)) =
      ((4 * Real.sin (t-l) * Real.sin (t-h) : ℝ) : ℂ) := by
  have e : 4 * Real.sin (t-l) * Real.sin (t-h) =
      2 * (Real.cos (l-h) - Real.cos (2*t-l-h)) := by
    rw [Real.cos_sub_cos,show (l-h+(2*t-l-h))/2 = t-h by ring,
      show (l-h-(2*t-l-h))/2 = -(t-l) by ring,Real.sin_neg]
    ring
  rw [arc,e,← Complex.exp_neg,← Complex.exp_add,← Complex.exp_add,
    show -(l+h : ℂ)*Complex.I + 2*t*Complex.I = (2*t-l-h : ℂ)*Complex.I by ring,
    show (l+h : ℂ)*Complex.I + -(2*t*Complex.I) = -(2*t-l-h : ℂ)*Complex.I by ring,
    sub_sub,← Complex.two_cos]
  push_cast
  ring

theorem arc_pow (m i j p : ℕ) :
    arc (i*(π/m)) (j*(π/m)) (Complex.exp (2*π*Complex.I/m) ^ p) =
    ((4 * Real.sin ((p : ℝ)*(π/m) - i*(π/m)) *
        Real.sin ((p : ℝ)*(π/m) - j*(π/m)) : ℝ) : ℂ) := by
  rw [← Complex.exp_nat_mul, ← arc_exp]
  congr 2
  push_cast
  ring

theorem arc_pos {m i j p : ℕ} (hij : i ≤ j) (hj : j < m) (hp : p < m)
    (hout : p < i ∨ j < p) :
    0 < 4 * Real.sin ((p : ℝ)*(π/m) - i*(π/m)) *
      Real.sin ((p : ℝ)*(π/m) - j*(π/m)) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have d := div_pos pi_pos hm
  have bd (l : ℕ) (hl : l < m) : (l : ℝ)*(π/m) < π := by
    simpa only [mul_div_cancel₀ _ hm.ne'] using
      (mul_lt_mul_of_pos_right (show (l : ℝ) < m by exact_mod_cast hl) d)
  have pos (l : ℕ) : 0 ≤ (l : ℝ)*(π/m) := by positivity
  have mono (u v : ℕ) (h : u < v) : (u : ℝ)*(π/m) < v*(π/m) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast h) d
  rcases hout with h|h
  · have neg (l : ℕ) (hl : l < m) (e : p < l) :
        Real.sin ((p : ℝ)*(π/m) - l*(π/m)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (mono _ _ e)) (by linarith [bd l hl,pos p])
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (neg _ (hij.trans_lt hj) h))
      (neg _ hj (h.trans_le hij))
  have ps (l : ℕ) (e : l < p) : 0 < Real.sin ((p : ℝ)*(π/m) - l*(π/m)) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mono _ _ e)) (by linarith [bd p hp,pos l])
  exact mul_pos (mul_pos (by norm_num) (ps _ (hij.trans_lt h))) (ps _ h)

variable {I : Type} [Fintype I] (f r : I → ℂ)

theorem arc_mem (ho : (1 : I → ℂ) ∈ tests f) (hr : r ∈ tests f)
    (hi : (fun x => (r x)⁻¹) ∈ tests f) (l h : ℝ) :
    (fun x => arc l h (r x)) ∈ tests f := by
  simpa only [Pi.smul_def, Pi.sub_def, smul_eq_mul, Pi.one_def, mul_one, arc] using
    (tests f).sub_mem ((tests f).sub_mem ((tests f).smul_mem
      ((2*Real.cos (l-h) : ℝ) : ℂ) ho)
      ((tests f).smul_mem (Complex.exp (-(l+h : ℂ)*Complex.I)) hr))
      ((tests f).smul_mem (Complex.exp ((l+h : ℂ)*Complex.I)) hi)

def RealNonpos (w : ℂ) : Prop := ∃ z : ℝ, z ≤ 0 ∧ w = (z : ℂ)

/-- The phases of the remaining summands are strictly outside the closed arc. -/
def OutsideArc (q : ℂ) (m i j : ℕ) (r : ℂ) : Prop :=
  ∃ p : ℕ, p < m ∧ (p < i ∨ j < p) ∧ r = q ^ p

theorem tests_arc_support {q : ℂ} {m i j : ℕ}
    (hq : q = Complex.exp (2*π*Complex.I/m)) (hij : i ≤ j) (hj : j < m)
    (ho : (1 : I → ℂ) ∈ tests f) (hr : r ∈ tests f)
    (hi : (fun x => (r x)⁻¹) ∈ tests f)
    (P : I → Prop) (ends : ∀ x, P x → r x = q ^ i ∨ r x = q ^ j)
    (hs : ∀ x, f x ≠ 0 → P x ∨ OutsideArc q m i j (r x) ∧ RealNonpos (f x))
    : ∀ y, f y ≠ 0 → P y := by
  let g := fun y => arc (i*(π/m)) (j*(π/m)) (r y)
  have he : ∑ y, f y * g y = 0 := arc_mem f r ho hr hi _ _
  have sign (y : I) (hy : f y ≠ 0) (h : ¬ P y) : (f y * g y).re < 0 := by
    obtain ⟨⟨p,hp,hout,hrp⟩,z,hz,e⟩ := (hs y hy).resolve_left h
    have hz' : z ≠ 0 := fun t => hy (by rw [e,t,Complex.ofReal_zero])
    dsimp only [g]
    rw [e,hrp,hq,arc_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_neg_of_neg_of_pos (lt_of_le_of_ne hz hz') (arc_pos hij hj hp hout)
  have support (y : I) (hy : f y ≠ 0) : P y := by
    by_contra h
    have neg : ∑ z, (f z * g z).re < 0 := by
      refine sum_neg' ?_ ⟨y,mem_univ _,sign y hy h⟩
      intro z _
      by_cases hz : f z = 0
      · simp [hz]
      by_cases pz : P z
      · rcases ends z pz with h|h <;> simp [g,h,hq,arc_pow]
      exact (sign z hz pz).le
    rw [← Complex.re_sum,he,Complex.zero_re] at neg
    exact (lt_irrefl _) neg
  exact support

theorem tests_two (ho : (1 : I → ℂ) ∈ tests f) (hr : r ∈ tests f)
    (P : I → Prop) (s t : ℂ) (ends : ∀ x, P x → r x = s ∨ r x = t)
    (inj : ∀ x y, P x → P y → r x = r y → x = y)
    (support : ∀ y, f y ≠ 0 → P y)
    (x : I) : f x = 0 := by
  by_contra hx
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℂ, r x ≠ c ∧ ∀ y, P y → r y ≠ c → r y = r x := by
    by_cases h : s = t
    · exact ⟨r x + 1, by simp, fun y hy _ => by
        have h1 := ends x (support x hx)
        have h2 := ends y hy
        grind⟩
    rcases ends x (support x hx) with he|he
    · exact ⟨t,he ▸ h,fun y hy ne => ((ends y hy).resolve_right ne).trans he.symm⟩
    exact ⟨s,he ▸ Ne.symm h,fun y hy ne => ((ends y hy).resolve_left ne).trans he.symm⟩
  have hm : (fun y => r y - c) ∈ tests f := by
    simpa only [Pi.sub_def, Pi.smul_def, smul_eq_mul, Pi.one_def,mul_one] using
      (tests f).sub_mem hr ((tests f).smul_mem c ho)
  exact sub_ne_zero.mpr hc (tests_single f hm x hx (fun y hy hn =>
    inj y x (support y hy) (support x hx) (hc' y (support y hy) (sub_ne_zero.mp hn))))

theorem tests_arc {q : ℂ} {m i j : ℕ}
    (hq : q = Complex.exp (2*π*Complex.I/m)) (hij : i ≤ j) (hj : j < m)
    (ho : (1 : I → ℂ) ∈ tests f) (hr : r ∈ tests f)
    (hi : (fun x => (r x)⁻¹) ∈ tests f)
    (P : I → Prop) (ends : ∀ x, P x → r x = q ^ i ∨ r x = q ^ j)
    (inj : ∀ x y, P x → P y → r x = r y → x = y)
    (hs : ∀ x, f x ≠ 0 → P x ∨ OutsideArc q m i j (r x) ∧ RealNonpos (f x))
    (x : I) : f x = 0 := by
  exact tests_two f r ho hr P _ _ ends inj (tests_arc_support f r hq hij hj ho hr hi P ends hs) x

end CatLib.WZW
