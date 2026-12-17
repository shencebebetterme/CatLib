/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:11:25 +08:00
-/
import CatLib.Modular.WZW.TypeAVectorClosure

/-! # Probes, closed decompositions and the vector products of type A -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] DynkinType.LongestAction.projectedTensorCategory
  Abelian.hasFiniteBiproducts

variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.A n hn
variable (h : DynkinType.LongestAction (DynkinType.A n hn) k)

example (r : TypeA.VectorRetracts hn hk)
    (wall : ∀ (a : Weight (T) k) (m : ℕ) (v : Fin m → Weight (T) (k+1)),
      (a.integrableModule ⊗ (TypeA.exterior hn hk 1).integrableModule ≅
        ⨁ fun j => (v j).closedModule hk) →
      ∀ j, (T).level (v j).val = k+1 → (T).probeValue k ((v j).closedModule hk) 0 = 0) :
    h.SurvivingClosed :=
  TypeA.survivingClosed_of_shifts hn hk h (fun a {m} => wall a m) r

#print axioms DynkinType.probeValue_tensor
#print axioms DynkinType.probeValue_decomposition
#print axioms DynkinType.closed_probe_product
#print axioms DynkinType.LongestAction.surviving_support_of_decomposition
#print axioms DynkinType.LongestAction.tensor_support_of_decomposition
#print axioms TypeA.exterior_word
#print axioms TypeA.vector_generates
#print axioms TypeA.survivingClosed_of_vector
#print axioms TypeA.survivingClosed_of_shifts
