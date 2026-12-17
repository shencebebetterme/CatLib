/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:23:11 +08:00
-/
import CatLib.Modular.WZW.G2Realizable

/-! # The short and long fundamental modules at G₂ WZW parameters -/

open CatLib CatLib.WZW CategoryTheory QuantumGroup QuantumGroup.Lusztig
variable {k : ℕ}

-- Both directions cross the middle of the double string with coefficient 1.
example (D : Datum ℂ (Fin 2)) (h : D.A = CartanMatrix.G₂.transpose) :
    (G2Vector.representation D h).ρ (dp D .neg 1 2) (G2Vector.basis D h 2) =
      G2Vector.basis D h 4 := by
  rw [G2Vector.dp_two_basis, ite_eq_left (by decide)]
  rfl

example (D : Datum ℂ (Fin 2)) (h : D.A = CartanMatrix.G₂.transpose) :
    (G2Vector.representation D h).ρ (dp D .pos 1 2) (G2Vector.basis D h 4) =
      G2Vector.basis D h 2 := by
  rw [G2Vector.dp_two_basis, ite_eq_left (by decide)]
  rfl

example : ∀ i : Fin 2, Realizable (DynkinType.G₂.quantumDatum 2) (Pi.single i 1) :=
  DynkinType.realizable_fundamental_G₂ 2

example (a : Weight .G₂ k) : a.highestVector ≠ 0 := a.highestVector_ne_zero_G₂

example (a : Weight .G₂ k) :
    ∃ X : DynkinType.G₂.WeightModules k, Simple X ∧
      ∃ x : X.obj.V, GradedHighest a.val X x := a.exists_simple_G₂

#print axioms G2Vector.relations
#print axioms G2Vector.dp_two_basis
#print axioms G2Vector.highest
#print axioms DynkinType.realizable_fundamental_G₂
#print axioms Weight.highestVector_ne_zero_G₂
#print axioms Weight.exists_simple_G₂
