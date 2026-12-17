/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:19:17 +08:00
-/
import CatLib.Modular.WZW.ClosedSummand
import CatLib.Modular.WZW.TypeFReverse
import CatLib.Modular.WZW.TypeFVectorClosure

/-! # Detecting closed summands and reversing F₄ vector steps -/

open CatLib CatLib.WZW TypeF CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (hk : 1 ≤ k)

example {t : DynkinType} {X : t.TypeOneModules k} {v : X.obj.obj.V}
    (x : Weight t (k+1)) (he : X.obj.p.proj x.degree v = v) (hn : v ≠ 0)
    (hp : ∀ i n, 0 < n → X.obj.obj.ρ (dp (t.quantumDatum k) .pos i n) v = 0)
    {m : ℕ} (f : Fin m → Weight t (k+1)) (e : X ≅ ⨁ fun j => (f j).closedModule hk) :
    ∃ i, f i = x :=
  Weight.occurs_of_highest hk x (Weight.gradedHighest_of_killed x he hn hp) f e

example (hr : VectorRetracts hk) (a b : Weight .F₄ k) (j : Bool × Fin 12)
    (e : b.degree = a.degree + step j) :
    ∃ g : a.integrableModule ⟶ b.integrableModule ⊗ (vector hk).integrableModule, g ≠ 0 :=
  reverse_vector hk a b (hr a b j e)

#print axioms Weight.occurs_of_highest
#print axioms Weight.gradedHighest_of_killed
#print axioms TypeF.reverse_vector
#print axioms TypeF.survivingClosed_of_shifts
