/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:10:53 +08:00
-/
import CatLib.Modular.WZW.ClosedBalancing

/-! # The conjugate balancing identity as a second closed-alcove probe -/

open CatLib CatLib.WZW DynkinType CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k) (a b : Weight t k)

example : closedTwist k (closedLabel a) = a.twist := closedTwist_closedLabel a

example {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk) :
    ∑ i, t.probeValue k ((f i).closedModule hk) 0 * (closedTwist k (f i))⁻¹ =
      t.probeValue k a.integrableModule 0 * star (t.probeValue k b.integrableModule a.val) *
        a.twist⁻¹ * b.twist⁻¹ := by
  simpa only [star_sum, star_mul', star_probeValue_zero, star_closedTwist, star_twist] using
    congrArg star (closed_balancing hk a b f e)

#print axioms DynkinType.star_probeValue_zero
#print axioms DynkinType.LongestAction.closed_line_twist
#print axioms DynkinType.closed_balancing
