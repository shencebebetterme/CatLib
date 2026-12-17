/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:39 +08:00
-/
module

public import CatLib.Modular.WZW.TypeAVectorSteps
public import CatLib.Modular.WZW.ProductSteps

/-! # The type A closure criterion for vector products

Only the wall summands in decompositions of vector products need vanish.
The interior summand condition gives tensor generation by the vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
  (h : DynkinType.LongestAction (DynkinType.A n hn) k)
local notation "T" => DynkinType.A n hn

theorem survivingClosed_of_shifts
    (hz : ∀ (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
      (_ : a.integrableModule ⊗ (exterior hn hk 1).integrableModule ≅
        ⨁ fun i => (f i).closedModule hk) (i : Fin m),
      (T).level (f i).val = k+1 → (T).probeValue k ((f i).closedModule hk) 0 = 0)
    (hr : VectorRetracts hn hk) : h.SurvivingClosed := by
  apply survivingClosed_of_vector hn hk h hr
  intro a
  have le : (T).level a.val.val + (T).level (exterior hn hk 1).val ≤ k+1 :=
    Nat.add_le_add a.val.property (exterior_level hn 1)
  obtain ⟨_,v,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a.val (exterior hn hk 1) le
  exact h.surviving_support_of_decomposition hk a (vector hn hk h) v e (hz a.val v e)

end CatLib.WZW.TypeA
