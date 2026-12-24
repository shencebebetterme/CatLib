/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:54:13 +08:00
-/
module

public import Mathlib.Analysis.Complex.Hadamard

/-! # Algebraic curves with bounded holomorphic coefficients on a strip

The vector spaces need no chosen topology. Closing the constant curves
under addition and scalar multiplication by bounded entire-on-the-strip
functions suffices for applying the three-lines theorem to multilinear forms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Complex.HadamardThreeLines
open Finset
set_option backward.isDefEq.respectTransparency false

/-- Entire functions bounded on the closed vertical strip of width one. -/
structure StripRegular (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bound : ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc (0 : ℝ) 1 → ‖f z‖ ≤ C

namespace StripRegular
variable {f g : ℂ → ℂ}

theorem const (x : ℂ) : StripRegular (fun _ => x) :=
  ⟨differentiable_const _,‖x‖,fun _ _ => le_rfl⟩

theorem add (hf : StripRegular f) (hg : StripRegular g) :
    StripRegular (fun z => f z + g z) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  exact ⟨hf.diff.add hg.diff,a+b,fun z hz =>
    (norm_add_le _ _).trans (add_le_add (ha z hz) (hb z hz))⟩

theorem mul (hf : StripRegular f) (hg : StripRegular g) :
    StripRegular (fun z => f z * g z) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  refine ⟨hf.diff.mul hg.diff,a*b,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha z hz) (hb z hz) (norm_nonneg _) ((norm_nonneg _).trans (ha z hz))

theorem exp {θ : ℝ} (ht : θ ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    StripRegular (fun z => Complex.exp ((z-θ) * a)) := by
  refine ⟨by fun_prop,Real.exp |a|,?_⟩
  intro z hz
  rw [Complex.norm_exp,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2,hz.1,hz.2]

theorem three_lines (hf : StripRegular f) {a b : ℝ}
    (ha : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ a) (hb : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ b)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : ‖f z‖ ≤ a ^ (1-z.re) * b ^ z.re := by
  obtain ⟨c,hc⟩ := hf.bound
  apply norm_le_interp_of_mem_verticalClosedStrip₀₁' f hz hf.diff.diffContOnCl _ ha hb
  exact ⟨c,fun _ ⟨z,hz,e⟩ => e ▸ hc z hz⟩

theorem constant_bound (hf : StripRegular f) {a : ℝ} (p : 0 ≤ a)
    (ha : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ a) (hb : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ a)
    {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : ‖f z‖ ≤ a := by
  refine (hf.three_lines ha hb hz).trans_eq ?_
  rw [← Real.rpow_add_of_nonneg p (sub_nonneg.mpr hz.2) hz.1,sub_add_cancel,Real.rpow_one]

end StripRegular

inductive StripCurve {A : Type*} [AddCommMonoid A] [Module ℂ A] : (ℂ → A) → Prop where
  | const (v : A) : StripCurve (fun _ => v)
  | add {f g : ℂ → A} : StripCurve f → StripCurve g → StripCurve (fun z => f z + g z)
  | smul {c : ℂ → ℂ} {f : ℂ → A} :
      StripRegular c → StripCurve f → StripCurve (fun z => c z • f z)

namespace StripCurve
variable {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
    {f : ℂ → A}

theorem scalar {g : ℂ → ℂ} (hg : StripCurve g) : StripRegular g := by
  induction hg with
  | const x => exact .const x
  | add _ _ ih ik => exact .add ih ik
  | smul hc _ ih => exact .mul hc ih

theorem sum {I : Type*} (s : Finset I) {v : I → ℂ → A} (h : ∀ i, StripCurve (v i)) :
    StripCurve (fun z => ∑ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : A)
  | @insert i s n ih => simp only [sum_insert n]; exact .add (h i) ih

theorem map (hf : StripCurve f) (L : A →ₗ[ℂ] B) : StripCurve (fun z => L (f z)) := by
  induction hf with
  | const x => exact .const _
  | add _ _ ih ik => simp only [map_add]; exact .add ih ik
  | smul hc _ ih => simp only [map_smul]; exact .smul hc ih

theorem apply {g : ℂ → A →ₗ[ℂ] B} (hg : StripCurve g) (hf : StripCurve f) :
    StripCurve (fun z => g z (f z)) := by
  induction hg with
  | const L => exact hf.map L
  | add _ _ ih ik => exact .add ih ik
  | smul hc _ ih => exact .smul hc ih

theorem bilin {g : ℂ → B} {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (hf : StripCurve f) (hg : StripCurve g) (L : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    StripCurve (fun z => L (f z) (g z)) :=
  (hf.map L).apply hg

theorem mul {R : Type*} [Ring R] [Algebra ℂ R] {x y : ℂ → R}
    (hx : StripCurve x) (hy : StripCurve y) : StripCurve (fun z => x z * y z) :=
  hx.bilin hy (LinearMap.mul ℂ R)

end StripCurve
end CatLib
