/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:24:52 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Discriminant

/-! # Traces of squares in the negative eigenspace of an involution -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal

/-- An integral anti-invariant cannot have square one or the square of a
golden unit. This gives a trace bound even if the square is rational. -/
theorem anti_trace {x : ℂ} (hx : IsIntegral ℤ x) (τ σ : ℂ ≃ₐ[ℚ] ℂ)
    (neg : τ x = -x) (orbit : ∀ γ : ℂ ≃ₐ[ℚ] ℂ, γ (x^2) = x^2 ∨ γ (x^2) = σ (x^2))
    (real : (x.re : ℂ) = x) (real' : ((σ x).re : ℂ) = σ x) :
    ∃ t : ℤ, (t:ℂ) = x^2 + (σ x)^2 ∧ (t = 0 ∧ x = 0 ∨ 4 ≤ t) := by
  by_cases z : x = 0
  · exact ⟨0,by simp [z],Or.inl ⟨rfl,z⟩⟩
  have ns : x^2 ≠ 1 := by
    intro e
    have fixed : τ x = x := by rcases sq_eq_one_iff.mp e with h|h <;> simp [h]
    exact z (by linear_combination (neg-fixed)/2)
  have p := hx.pow 2
  have q : IsIntegral ℤ ((σ x)^2) := (show IsIntegral ℤ (σ x) from hx.map σ.toRingHom.toIntAlgHom).pow 2
  have pair (γ : ℂ ≃ₐ[ℚ] ℂ) :
      γ (x^2) = x^2 ∧ γ ((σ x)^2) = (σ x)^2 ∨ γ (x^2) = (σ x)^2 ∧ γ ((σ x)^2) = x^2 := by
    have a := orbit γ
    have b : γ (σ (x^2)) = x^2 ∨ γ (σ (x^2)) = σ (x^2) := orbit (σ.trans γ)
    rw [map_pow σ] at a b
    by_cases eq : (σ x)^2 = x^2
    · rw [eq] at a ⊢
      exact Or.inl ⟨a.elim id id,a.elim id id⟩
    have ne := γ.injective.ne eq
    rcases a with h|h
    · exact Or.inl ⟨h,b.resolve_left fun e => ne (e.trans h.symm)⟩
    · exact Or.inr ⟨h,b.resolve_right fun e => ne (e.trans h.symm)⟩
  obtain ⟨t,ht⟩ := integer_of_fixed_complex (p.add q) fun γ => by
    rcases pair γ with ⟨a,b⟩|⟨a,b⟩ <;> rw [map_add,a,b]; ring
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (p.mul q) fun γ => by
    rcases pair γ with ⟨a,b⟩|⟨a,b⟩ <;> rw [map_mul,a,b]; ring
  have tr : (t:ℝ) = x.re^2 + (σ x).re^2 := by
    apply Complex.ofReal_injective
    push_cast
    rwa [real,real']
  have nr : (n:ℝ) = x.re^2 * (σ x).re^2 := by
    apply Complex.ofReal_injective
    push_cast
    rwa [real,real']
  have a : x.re ≠ 0 := fun e => z (by rw [← real,e,Complex.ofReal_zero])
  have b : (σ x).re ≠ 0 := fun e => (map_ne_zero σ).mpr z (by rw [← real',e,Complex.ofReal_zero])
  have tp : 0 < t := by exact_mod_cast (show (0:ℝ) < t by rw [tr]; positivity)
  have np : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [nr]; positivity)
  have le : 4*n ≤ t^2 := by
    exact_mod_cast (show 4*(n:ℝ) ≤ (t:ℝ)^2 by nlinarith [sq_nonneg (x.re^2 - (σ x).re^2)])
  refine ⟨t,ht,Or.inr ?_⟩
  by_contra! h
  have pol : (x^2)^2 - (t:ℂ)*x^2 + n = 0 := by rw [ht,hn];ring
  interval_cases t <;> norm_num at le pol
  · omega
  · have : n = 1 := by omega
    rw [this,Int.cast_one] at pol
    exact ns (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination pol)))
  · have : n ≤ 2 := by omega
    interval_cases n <;> norm_num at pol
    · have e : (x^2-1)^2 = x^2 := by linear_combination pol
      have f : τ (x^2-1) = x^2-1 := by simp [neg]
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e|e <;> rw [e] at f <;>
        simp only [map_neg,neg,neg_neg] at f <;> apply z
      · linear_combination -f/2
      · linear_combination f/2
    · have e : (x^2-1)*(x^2-2) = 0 := by linear_combination pol
      have e2 := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ns))
      have e3 := congrArg σ e2
      rw [map_pow,map_ofNat] at e3
      norm_num [e2,e3] at ht

end CatLib.SmallGlobal
