/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:56:15 +08:00
-/
import CatLib.Modular.WZW.TypeBReverse
import CatLib.Modular.WZW.TypeBRotation
import CatLib.Modular.WZW.TypeBVectorClosure

/-! # Vector generation, reversal and the first-wall test in type B -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => DynkinType.B n hn

example (a c : Weight (T) k)
    (r : Retract c.integrableModule
      (a.integrableModule ⊗ (TypeB.vector hn hk).integrableModule)) :
    ∃ f : a.integrableModule ⟶ c.integrableModule ⊗ (TypeB.vector hn hk).integrableModule,
      f ≠ 0 :=
  TypeB.reverse_vector hn hk a c ⟨r⟩

example (h : (T).LongestAction k) (hk₂ : 2 ≤ k) (r : TypeB.VectorRetracts hn hk)
    (wall : ∀ (a : Weight (T) k) (m : ℕ) (v : Fin m → Weight (T) (k+1)),
      (a.integrableModule ⊗ (TypeB.vector hn hk).integrableModule ≅
        ⨁ fun j => (v j).closedModule hk) →
      ∀ j, (T).level (v j).val = k+1 → (T).probeValue k ((v j).closedModule hk) 0 = 0) :
    h.SurvivingClosed :=
  TypeB.survivingClosed_of_shifts hn hk h hk₂ (fun a {m} => wall a m) r

example (ne : ∀ a : Weight (T) 2, (T).level a.val = 2 →
    1 + ∑ j, TypeB.y hn 1 a.val j ≠ (1 + ∑ j, TypeB.y hn 1 0 j) *
      (-1 : ℂ) ^ a.val (TypeB.spinNode hn)) : (T).FirstWallVanishing 1 le_rfl :=
  TypeB.firstWall_one hn ne

#print axioms Weight.selfDual_of_negation
#print axioms TypeB.reverse_vector
#print axioms TypeB.vector_induction
#print axioms TypeB.survivingClosed_of_shifts
#print axioms TypeB.rotation
#print axioms TypeB.interior_one_sum
#print axioms TypeB.firstWall_one
