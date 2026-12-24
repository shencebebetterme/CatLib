/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:14:41 +08:00
-/
module

public import CatLib.FusionRing.BasedExamples

/-! # Positive multiples of faithful finite traces -/

@[expose] public section
namespace CatLib
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem IsPositiveTrace.scale {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
    {a : ℝ} (ha : 0 < a) : IsPositiveTrace ((a : ℂ) • t) := by
  refine ⟨fun x y => by simp only [LinearMap.smul_apply,ht.1 x y],fun x => ?_,fun x hx => ?_⟩
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,ht.2.1,star_smul,
      Complex.star_def,Complex.conj_ofReal]
  · obtain ⟨r,p,e⟩ := ht.2.2 x hx
    refine ⟨a*r,mul_pos ha p,?_⟩
    rw [LinearMap.smul_apply,e,smul_eq_mul,Complex.ofReal_mul]

end CatLib
