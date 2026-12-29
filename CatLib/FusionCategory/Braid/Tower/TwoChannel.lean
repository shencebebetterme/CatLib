/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:50:16 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Markov
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # A two-channel solution of the braid relation

Given projections on the adjacent pairs, the two triple compressions
may have a common nonscalar term. It cancels from the braid relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter MonoidalLinear MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] {A : C}

/-- The eigenvalues on the complementary channels are `a` and `a + b`. -/
def twoChannel (a b : k) (P : A ⟶ A) := a • 𝟙 A + b • P

namespace twoChannel

variable (a b : k) {P Q V : A ⟶ A}

theorem square (h : P ≫ P = P) :
    twoChannel a b P ≫ twoChannel a b P =
      (-(a * (a+b))) • 𝟙 A + (2*a+b) • twoChannel a b P := by
  simp only [twoChannel,Preadditive.add_comp,Preadditive.comp_add,
    Linear.smul_comp,Linear.comp_smul,id_comp,comp_id,h]
  module

theorem braid (h : P ≫ P = P) (g : Q ≫ Q = Q) {z : k}
    (u : P ≫ Q ≫ P = z • P + V) (v : Q ≫ P ≫ Q = z • Q + V)
    (w : a * (a+b) + b^2 * z = 0) :
    twoChannel a b Q ≫ twoChannel a b P ≫ twoChannel a b Q =
      twoChannel a b P ≫ twoChannel a b Q ≫ twoChannel a b P := by
  simp only [twoChannel,Preadditive.add_comp,Preadditive.comp_add,
    Linear.smul_comp,Linear.comp_smul,id_comp,comp_id,h,g,u,v]
  linear_combination (norm := module) b • (w • (Q - P))

end twoChannel
end CatLib.BraidTower
