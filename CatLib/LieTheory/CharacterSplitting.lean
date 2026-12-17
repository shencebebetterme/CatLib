/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:51:24 +08:00
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Splitting a Lie extension using a one-dimensional representation -/

@[expose] public section
namespace CatLib.LieTheory
variable {K E L : Type*} [Field K] [LieRing E] [LieAlgebra K E] [LieRing L] [LieAlgebra K L]

/-- The kernel of a character `χ` of a Lie algebra is a Lie ideal. -/
def characterKernel (χ : E →ₗ[K] K) (hχ : ∀ x y : E, χ ⁅x,y⁆ = 0) : LieIdeal K E where
  toSubmodule := LinearMap.ker χ
  lie_mem {x y} _ := hχ x y

/-- If `p` has one-dimensional kernel and the character of a line is
nonzero on a generator `c`, then the character kernel projects isomorphically
to the base. The inverse gives a Lie splitting. This applies both to weight
one in BK 7.10.21 and to weight −2 in BK 7.10.23. -/
noncomputable def characterKernelEquiv (p : E →ₗ⁅K⁆ L) (surj : Function.Surjective p)
    (c : E) (ker : p.ker.toSubmodule = Submodule.span K {c})
    (χ : E →ₗ[K] K) (hχ : ∀ x y : E, χ ⁅x,y⁆ = 0) (hc : χ c ≠ 0) :
    characterKernel χ hχ ≃ₗ⁅K⁆ L := by
  have pc : p c = 0 := by
    change c ∈ p.ker.toSubmodule
    rw [ker]
    exact Submodule.mem_span_singleton_self _
  refine LieEquiv.ofBijective (p.comp (characterKernel χ hχ).incl) ⟨?_, ?_⟩
  · intro x y h
    have hm : (x : E) - (y : E) ∈ p.ker.toSubmodule := by
      change p ((x : E) - (y : E)) = 0
      rw [map_sub, sub_eq_zero]
      exact h
    rw [ker, Submodule.mem_span_singleton] at hm
    obtain ⟨r, hr⟩ := hm
    have hz : r * χ c = 0 := by
      rw [← smul_eq_mul, ← map_smul, hr, map_sub,
        show χ x = 0 from x.property, show χ y = 0 from y.property, sub_zero]
    rw [(mul_eq_zero.mp hz).resolve_right hc, zero_smul] at hr
    exact Subtype.ext (sub_eq_zero.mp hr.symm)
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    refine ⟨⟨x - (χ x / χ c) • c, ?_⟩, ?_⟩
    · change χ (x - (χ x / χ c) • c) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]
    · change p (x - (χ x / χ c) • c) = p x
      rw [map_sub, map_smul, pc, smul_zero, sub_zero]

end CatLib.LieTheory
