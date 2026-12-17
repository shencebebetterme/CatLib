/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:12:12 +08:00
-/
module

public import CatLib.LinearAlgebra.Cauchy
public import CatLib.Models.WZW.ExceptionalFour.ReconstructionData

/-! # Injectivity of the Cauchy system for the one-projector blocks -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open scoped Classical
set_option maxHeartbeats 900000

theorem q_ne : q ≠ 0 := Complex.exp_ne_zero _
theorem b_ne (i : Path) : b i ≠ 0 := by
  rw [b,twist_pow,twist_pow]
  exact div_ne_zero (pow_ne_zero _ q_ne) (pow_ne_zero _ q_ne)
theorem u_ne (a : Target) : u a ≠ 0 := by
  rw [u,twist_pow,twist_pow]
  exact div_ne_zero (pow_ne_zero _ q_ne) (pow_ne_zero _ q_ne)
theorem D_ne (a : Target) : D a ≠ 0 := Complex.ofReal_ne_zero.mpr (dim_pos _).ne'

variable {p : Target → Path → ℂ} {w r : Path → ℂ} {H : Target → Matrix Path Path ℂ}

theorem Arithmetic.unique (T : Arithmetic p w r H) (a : Target) (ha : external a)
    (v : Path → ℂ) (support : ∀ i, ¬ active a i → v i = 0)
    (eq : ∀ i, active a i → ∑ j, f a i j * (skein e1 * v j) = e1 - g a i) :
    ∀ i, v i = p a i := by
  let x := fun i => q^2 * b i / u a
  have inj : Function.Injective x := by
    intro i j e
    exact T.inj (mul_left_cancel₀ (pow_ne_zero _ q_ne) ((div_left_inj' (u_ne a)).mp e))
  have d (i j) : 1 - x i * b j = den a i j := by unfold den ratio x; ring
  let s := Finset.univ.filter (active a)
  have mem (i) : i ∈ s ↔ active a i := by simp [s]
  have np : ¬ paired a := (show ∀ l, external l → ¬paired l by decide +kernel) _ ha
  have e (i : Path) (hi : i ∈ s) :
      ∑ j ∈ s, (1 - x i * b j)⁻¹ * (skein e1 * (v j - p a j)) = 0 := by
    have l := (mem _).mp hi
    unfold s
    rw [Finset.sum_filter]
    have e := (eq i l).trans (T.cauchy a i ha l).symm
    rw [← sub_eq_zero,← Finset.sum_sub_distrib] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro j _
    rw [d]
    by_cases hj : active a j
    · simp [hj,f,mul_sub]
    · simp [hj, support j hj, T.pad a j hj]
  intro i
  by_cases hi : active a i
  · have nd : ∀ l ∈ s, ∀ j ∈ s, 1 - x l * b j ≠ 0 := by
      intro l hl j hj
      rw [d]
      exact T.denom a l j ((mem _).mp hl) ((mem _).mp hj) (.inl np)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (cauchy_unique x b inj T.inj s nd
      (fun j => skein e1 * (v j - p a j)) e i ((mem i).mpr hi))).resolve_left T.mu)
  · rw [support i hi,T.pad a i hi]

end CatLib.WZW.ExceptionalFour
