/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:48:09 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylConjugation

/-! # Signed normalization of the reflection on the divided powers -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CatLib.QuantumGroup.Lusztig.WeightModule
noncomputable section

variable {k ι : Type} [Field k] {D : Datum k ι} {X : WeightModule D}
  (i : ι) (hX : X.HasIntegralWeights)

example (n : ℕ) :
    (Weyl.equiv X i hX).conj (X.obj.ρ (dp D .pos i n)) =
      (-weight (D.param i) (1+n))^n •
        X.obj.ρ (dp D .neg i n * specialize D (torusInv D i)^n) :=
  Weyl.conj_pos i hX n

example :
    (Weyl.equiv X i hX).conj (X.obj.ρ (dp D .neg i 1)) =
      -X.obj.ρ (dp D .pos i 1 * specialize D (torus D i)) := by
  rw [Weyl.conj_neg, Nat.cast_one, neg_add_cancel, weight_zero, pow_one, pow_one,
    neg_one_smul]

example {a : ι → ℤ} {x : X.obj.V} (hx : X.HighestAt i a x) {m : ℕ} (hm : a i = m)
    (r : Fin (m+1)) :
    Weyl.operator X i (X.obj.ρ (dp D .neg i r.val) x) =
      (-weight (D.param i) (-1-(m : ℤ)+r.val))^r.val • X.obj.ρ (dp D .neg i (m-r.val)) x :=
  Weyl.string i hx hm (Nat.le_of_lt_succ r.isLt)

#print axioms IntegralWeight.binomial_reflected
#print axioms Weyl.straighten
#print axioms Weyl.weighted_eq
#print axioms Weyl.string
#print axioms Weyl.conj_pos
#print axioms Weyl.conj_neg
#print axioms Weyl.conj_torus
#print axioms Weyl.conj_torusInv
#print axioms Weyl.conj_torus_of_ne
#print axioms Weyl.conj_torusInv_of_ne
