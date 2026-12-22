/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:52:57 +08:00
-/
module

public import CatLib.NumberTheory.FixedIntegers

/-! # Small discriminants of totally real quadratic integers -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal

theorem discriminant {x : ℂ} (hx : IsIntegral ℤ x) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (orb : ∀ τ : ℂ ≃ₐ[ℚ] ℂ, τ x = x ∨ τ x = σ x)
    (real : (x.re : ℂ) = x) (real' : ((σ x).re : ℂ) = σ x) :
    ∃ m : ℤ, (m:ℂ) = (x - σ x)^2 ∧ (m = 0 ∨ m = 5 ∨ 8 ≤ m) := by
  by_cases e : σ x = x
  · exact ⟨0,by simp [e],Or.inl rfl⟩
  have pair (τ : ℂ ≃ₐ[ℚ] ℂ) :
      τ x = x ∧ τ (σ x) = σ x ∨ τ x = σ x ∧ τ (σ x) = x := by
    have ne := τ.injective.ne e
    have h : τ (σ x) = x ∨ τ (σ x) = σ x := orb (σ.trans τ)
    rcases orb τ with a|a
    · exact Or.inl ⟨a,h.resolve_left fun b => ne (b.trans a.symm)⟩
    · exact Or.inr ⟨a,h.resolve_right fun b => ne (b.trans a.symm)⟩
  have hy : IsIntegral ℤ (σ x) := hx.map σ.toRingHom.toIntAlgHom
  obtain ⟨t,ht⟩ := integer_of_fixed_complex (hx.add hy) fun τ => by
    rcases pair τ with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,add_comm]
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (hx.mul hy) fun τ => by
    rcases pair τ with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,mul_comm]
  let m := t^2-4*n
  have hm : (m:ℂ) = (x - σ x)^2 := by
    dsimp [m]
    push_cast
    rw [ht,hn]
    ring
  have pos : 0 ≤ m := by
    have h : (m:ℝ) = (x.re - (σ x).re)^2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast,Complex.ofReal_pow,Complex.ofReal_sub,real,real',hm]
    exact_mod_cast (show 0 ≤ (m:ℝ) by rw [h]; exact sq_nonneg _)
  have ns (z : ℤ) : m ≠ z^2 := by
    intro eq
    have root : (x - σ x)^2 = (z:ℂ)^2 := by rw [← hm,eq,Int.cast_pow]
    have fixed : σ (x - σ x) = x - σ x := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ root with h|h <;> simp [h]
    rw [map_sub,(pair σ).resolve_left (fun h => e h.1) |>.2] at fixed
    exact e (by linear_combination fixed / 2)
  have res : t^2 % 4 = 0 ∨ t^2 % 4 = 1 := by
    rw [sq,Int.mul_emod]
    have u : 0 ≤ t % 4 := by omega
    have v : t % 4 < 4 := by omega
    interval_cases t % 4 <;> decide
  refine ⟨m,hm,?_⟩
  have h1 := ns 1
  have h2 := ns 2
  norm_num at h1 h2
  omega

end CatLib.SmallGlobal
