/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:49:38 +08:00
-/
module

public import CatLib.GroupTheory.BinaryHyperbolic
public import CatLib.Models.FiniteGroupRepresentations.IsocategoricalFunctor

/-! # Nonisomorphic isocategorical groups (Etingof–Gelaki Theorem 1.2) -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
namespace BinarySymplectic

theorem example_of_card [Finite V] (p : BinarySymplectic V) (big : 4 < Nat.card V) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H), Isocategorical p.affine H ∧
      ¬ Nonempty (p.affine ≃* H) := by
  obtain ⟨S⟩ := p.datum.exists_system
  exact ⟨S.Twist,inferInstance,inferInstance,S.isocategorical,p.not_isomorphic S big⟩

variable (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y] [FiniteDimensional (ZMod 2) Y]

/-- Theorem 1.2, also valid in half-dimension two. -/
theorem affine_example (dim : 2 ≤ Module.finrank (ZMod 2) Y) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H),
      Isocategorical (hyperbolic Y).affine H ∧ ¬ Nonempty ((hyperbolic Y).affine ≃* H) := by
  apply example_of_card
  rw [space_order]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 2 < 2 * Module.finrank (ZMod 2) Y by omega)

end BinarySymplectic
end CatLib
