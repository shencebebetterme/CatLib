/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:39:14 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeMultiplicity

/-! # Reversing a multiplicity-one edge by rigidity -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts

namespace DynkinType
variable {t : DynkinType} {k : ℕ}

/-- Reversing a multiplicity-one edge preserves the comparison. -/
theorem reverse_difference (hk : 1 ≤ k) (a b c : Weight t k) (hb : MultiplicityFree hk b)
    (v : t.verlinde k b a c = 1) (w : t.verlinde k b c a = 1)
    (hr : Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) →
      ∃ u : a.integrableModule ⟶ c.integrableModule ⊗ b.integrableModule, u ≠ 0)
    {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (hz : probeDifference hk a b f (closedLabel c) = 0)
    {l : ℕ} (g : Fin l → Weight t (k+1))
    (d : c.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (g i).closedModule hk) :
    probeDifference hk c b g (closedLabel a) = 0 := by
  obtain ⟨u,hu⟩ := hr (retract_of_probeDifference hk a b f e c (v ▸ one_ne_zero) hz)
  apply (probeDifference_ratio hk c b g d hb a w (occurs_of_nonzero hk c b g d a u hu)).mpr
  rw [mul_comm, ← ratio_of_probeDifference hk a b f e hb c v hz, mul_comm]

end DynkinType
end CatLib.WZW
