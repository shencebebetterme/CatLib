/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:08:00 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.RotationTraceBound

/-! # Integral real parts of short rotation traces

The cubic rotation has integral twice-real-part, and the quartic rotation has
integral real part, including after a Galois automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexConjugate

private theorem integer_trace_of_roots {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) {n : ℕ} (period : T^n=1)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (k : ℤ)
    (roots : ∀ z : ℂ, z^n=1 → ∃ a : ℤ, (k:ℝ)*z.re=a) :
    ∃ a : ℤ, (k:ℝ)*(σ (LinearMap.trace ℂ V T)).re=a := by
  classical
  have add (s : Multiset ℂ) (hs : ∀ z∈s, z^n=1) :
      ∃ a : ℤ, (k:ℝ)*(σ s.sum).re=a := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | cons z s ih =>
      obtain ⟨b,hb⟩ := roots (σ z) (by rw [←map_pow,hs z (by simp),map_one])
      obtain ⟨c,hc⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      exact ⟨b+c,by simp only [Multiset.sum_cons,map_add,Complex.add_re,mul_add,hb,hc,Int.cast_add]⟩
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply add
  intro z hz
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr
    ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hz)).exists_hasEigenvector
  apply smul_left_injective ℂ hv.2
  simpa only [period,Module.End.one_apply,one_smul] using (hv.pow_apply n).symm

/-- Twice the real part of a conjugate of a trace of period three is integral. -/
theorem cubicTrace_twice_re_integer {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (period : T^3=1) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ a : ℤ, 2*(σ (LinearMap.trace ℂ V T)).re=a := by
  apply integer_trace_of_roots T period σ 2
  intro z h
  by_cases one : z=1
  · exact ⟨2,by simp [one]⟩
  have quad : z^2+z+1=0 :=
    (mul_eq_zero.mp (show (z^2+z+1)*(z-1)=0 by linear_combination h)).resolve_right (sub_ne_zero.mpr one)
  have nz : z≠0 := by intro e; simp [e] at h
  have inv : z^2=z⁻¹ := by apply (mul_left_inj' nz).mp; rw [inv_mul_cancel₀ nz]; linear_combination h
  rw [inv,Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by decide))] at quad
  refine ⟨-1,?_⟩
  have re := congrArg Complex.re quad
  simp only [Complex.add_re,Complex.conj_re,Complex.one_re,Complex.zero_re] at re
  push_cast
  linarith

/-- The real part of a conjugate of a trace of period four is integral. -/
theorem quarticTrace_re_integer {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (period : T^4=1) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ a : ℤ, (σ (LinearMap.trace ℂ V T)).re=a := by
  suffices h : ∃ a : ℤ, ((1:ℤ):ℝ)*(σ (LinearMap.trace ℂ V T)).re=a by simpa using h
  apply integer_trace_of_roots T period σ 1
  intro z h
  have sq : (z^2)^2=1 := by rwa [←pow_mul]
  rcases sq_eq_one_iff.mp sq with pos|neg
  · rcases sq_eq_one_iff.mp pos with h|h
    · exact ⟨1,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
  · have eq : z^2=Complex.I^2 := neg.trans Complex.I_sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> exact ⟨0,by simp [h]⟩

end CatLib
