/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:23:04 +08:00
-/
import CatLib.Modular.WZW.TypeCSummand
import CatLib.Modular.WZW.TypeCReverse
import CatLib.Modular.WZW.TypeCVectorClosure

/-! # Probes, closed decompositions and the vector products of type C -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory
  Abelian.hasFiniteBiproducts

variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.C n hn
variable (h : DynkinType.LongestAction (DynkinType.C n hn) k)

example (r : TypeC.VectorRetracts hn hk)
    (wall : ∀ (a : Weight (T) k) (m : ℕ) (v : Fin m → Weight (T) (k+1)),
      (a.integrableModule ⊗ (TypeC.exterior hn hk 1).integrableModule ≅
        ⨁ fun j => (v j).closedModule hk) →
      ∀ j, (T).level (v j).val = k+1 → (T).probeValue k ((v j).closedModule hk) 0 = 0) :
    h.SurvivingClosed :=
  TypeC.survivingClosed_of_shifts hn hk h (fun a {m} => wall a m) r

example (a c : Weight (T) k)
    (r : Retract c.integrableModule
      (a.integrableModule ⊗ (TypeC.exterior hn hk 1).integrableModule)) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (TypeC.exterior hn hk 1).integrableModule,
      f ≠ 0 :=
  TypeC.reverse_vector hn hk a c ⟨r⟩

#print axioms TypeC.vector_minuscule
#print axioms TypeC.step_permutation
#print axioms TypeC.vector_orbit
#print axioms TypeC.vector_mem
#print axioms TypeC.vector_summand
#print axioms TypeC.vector_multiplicity
#print axioms TypeC.vector_verlinde
#print axioms TypeC.vector_induction
#print axioms TypeC.vector_generates
#print axioms TypeC.survivingClosed_of_shifts
#print axioms Weight.minuscule_dual
#print axioms TypeC.vector_self_dual
#print axioms TypeC.reverse_vector
