/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:31:32 +08:00
-/
import CatLib.Modular.WZW.TypeDSummand
import CatLib.Modular.WZW.TypeDReverse
import CatLib.Modular.WZW.TypeDVectorClosure

/-! # The minuscule vector orbit and duality of type D -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory Limits
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.D n hn

example (a c : Weight (T) k) :
    (T).verlinde k (TypeD.vector hn hk) a c =
      if ∃ i : Bool × Fin n, c.degree = a.degree + TypeD.step i then 1 else 0 :=
  TypeD.vector_verlinde hn hk a c

example (a c : Weight (T) k)
    (r : Retract c.integrableModule
      (a.integrableModule ⊗ (TypeD.vector hn hk).integrableModule)) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (TypeD.vector hn hk).integrableModule,
      f ≠ 0 :=
  TypeD.reverse_vector hn hk a c ⟨r⟩

example (h : (T).LongestAction k) (hk₂ : 2 ≤ k) (r : TypeD.VectorRetracts hn hk)
    (wall : ∀ (a : Weight (T) k) (m : ℕ) (v : Fin m → Weight (T) (k+1)),
      (a.integrableModule ⊗ (TypeD.vector hn hk).integrableModule ≅
        ⨁ fun j => (v j).closedModule hk) →
      ∀ j, (T).level (v j).val = k+1 → (T).probeValue k ((v j).closedModule hk) 0 = 0) :
    h.SurvivingClosed :=
  TypeD.survivingClosed_of_shifts hn hk h hk₂ (fun a {m} => wall a m) r

example (h : (T).LongestAction 1) (hz : (T).FirstWallVanishing 1 le_rfl) :
    h.SurvivingClosed := h.survivingClosed_one_of_firstWall hz

#print axioms TypeD.step_permutation
#print axioms TypeD.vector_orbit
#print axioms TypeD.vector_mem
#print axioms TypeD.vector_summand
#print axioms TypeD.vector_multiplicity
#print axioms TypeD.vector_verlinde
#print axioms TypeD.vector_self_dual
#print axioms TypeD.reverse_vector
#print axioms TypeD.vector_induction
#print axioms TypeD.survivingClosed_of_shifts
#print axioms DynkinType.LongestAction.survivingClosed_one_of_firstWall
