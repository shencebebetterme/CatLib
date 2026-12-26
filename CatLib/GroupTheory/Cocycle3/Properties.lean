/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, GroupCohomology.Cocycle3.
-/
module
/-
3-cocycles of a group with values in a commutative group with trivial action.
-/
public import CatLib.GroupTheory.Cocycle3

@[expose] public section
/-! # Multiplicative 3-cocycles -/

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

theorem IsMulCocycle₃B.mul {ω ω' : G → G → G → M} (h : IsMulCocycle₃B ω)
    (h' : IsMulCocycle₃B ω') : IsMulCocycle₃B (ω * ω') := by
  intro g₁ g₂ g₃ g₄
  simp only [Pi.mul_apply]
  calc ω (g₁ * g₂) g₃ g₄ * ω' (g₁ * g₂) g₃ g₄ * (ω g₁ g₂ (g₃ * g₄) * ω' g₁ g₂ (g₃ * g₄))
      = ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) *
          (ω' (g₁ * g₂) g₃ g₄ * ω' g₁ g₂ (g₃ * g₄)) := mul_mul_mul_comm _ _ _ _
    _ = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄ *
          (ω' g₁ g₂ g₃ * ω' g₁ (g₂ * g₃) g₄ * ω' g₂ g₃ g₄) := by rw [h, h']
    _ = ω g₁ g₂ g₃ * ω' g₁ g₂ g₃ * (ω g₁ (g₂ * g₃) g₄ * ω' g₁ (g₂ * g₃) g₄) *
          (ω g₂ g₃ g₄ * ω' g₂ g₃ g₄) := by
        rw [mul_mul_mul_comm (ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄),
          mul_mul_mul_comm (ω g₁ g₂ g₃)]

theorem IsMulCocycle₃B.inv {ω : G → G → G → M} (h : IsMulCocycle₃B ω) : IsMulCocycle₃B ω⁻¹ := by
  intro g₁ g₂ g₃ g₄
  simp only [Pi.inv_apply]
  rw [← mul_inv, ← mul_inv, ← mul_inv, h]

end groupCohomology
