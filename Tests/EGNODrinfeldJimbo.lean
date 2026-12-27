/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:00:52 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HopfUniqueness
import CatLib.HopfAlgebra.Quantum.OneDimensional

/-! EGNO 5.7.1–5.7.2. Check both normalizations, the first nontrivial
Serre relation and the conventions for the Hopf structure. -/

open CatLib CatLib.QuantumGroup
open scoped TensorProduct

variable {k ι R : Type*} [Field k] [Ring R] [Algebra k R] (q : kˣ) (x y : R)

example : serre q 0 x y = x * y - y * x := by
  simp [serre, adString, bracket]

example : serre q 1 x y =
    x ^ 2 * y - ((q : k) + (q : k)⁻¹) • (x * y * x) + y * x ^ 2 := by
  change bracket (weight q 1) x (bracket (weight q (-1)) x y) = _
  simp only [bracket, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
    weight_eq, zpow_one, zpow_neg, mul_inv_cancel₀ q.ne_zero, one_smul,
    add_smul, sq, mul_assoc]
  abel

example (m : ℕ) (h : quantumFactorial q (m + 1) ≠ 0) :
    serre q m x y = 0 ↔ dividedSerre q m x y = 0 := serre_eq_zero_iff_divided q x y m h

variable (D : Datum k ι) (i : ι)

noncomputable example : HopfAlgebra k (U D) := inferInstance

example : HasBijectiveAntipode k (U D) := hasBijectiveAntipode D

example : Coalgebra.comul (R := k) (E D i) =
    E D i ⊗ₜ[k] K D i + 1 ⊗ₜ[k] E D i := comul_gen D (.E i)

example : Coalgebra.comul (R := k) (F D i) =
    F D i ⊗ₜ[k] 1 + Kinv D i ⊗ₜ[k] F D i := comul_gen D (.F i)

example : HopfAlgebra.antipode k (E D i) = -(E D i * Kinv D i) :=
  antipode_gen D (.E i)

example : HopfAlgebra.antipode k (F D i) = -(K D i * F D i) :=
  antipode_gen D (.F i)

#print axioms CatLib.QuantumGroup.quantumChoose_mul_factorials
#print axioms CatLib.QuantumGroup.serre_expansion
#print axioms CatLib.QuantumGroup.serre_eq_zero_iff_divided
#print axioms CatLib.QuantumGroup.serre_coproduct
#print axioms CatLib.QuantumGroup.serre_coproduct_flip
#print axioms CatLib.QuantumGroup.serre_antipode
#print axioms CatLib.QuantumGroup.serre_antipode_left
#print axioms CatLib.QuantumGroup.relations
#print axioms CatLib.QuantumGroup.lift
#print axioms CatLib.QuantumGroup.nodeMap
#print axioms CatLib.QuantumGroup.dividedSerre_E
#print axioms CatLib.QuantumGroup.dividedSerre_F
#print axioms CatLib.QuantumGroup.delta_relations
#print axioms CatLib.QuantumGroup.epsilon_relations
#print axioms CatLib.QuantumGroup.bialgebra
#print axioms CatLib.QuantumGroup.anti_relations
#print axioms CatLib.QuantumGroup.hopfAlgebra
#print axioms CatLib.QuantumGroup.chevalley_antipode_involutive
#print axioms CatLib.QuantumGroup.hasBijectiveAntipode
#print axioms CatLib.QuantumGroup.unique

-- The inverse classification realizes each prescribed toral sign.
example (s : ι → ↥({1, -1} : Set k)) (z : k) :
    (oneDimensionalEquiv D).symm s (K D i) z = (s i : k) * z :=
  oneDimensionalEquiv_symm_gen D s (.K i) z

example [Fintype ι] [CharZero k] :
    Nat.card (U D →ₐ[k] Module.End k k) = 2 ^ Fintype.card ι := by
  rw [card_oneDimensional, Nat.card_eq_fintype_card]

-- In characteristic two the signs collapse to the trivial representation.
example [Finite ι] (h : (2 : k) = 0) :
    Nat.card (U D →ₐ[k] Module.End k k) = 1 := by
  have e : (1 : k) = -1 := by rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two, h]
  rw [Nat.card_congr (oneDimensionalEquiv D), Nat.card_fun, Nat.card_coe_set_eq, ← e]
  simp

#print axioms CatLib.QuantumGroup.existsUnique_hopfAlgebra
#print axioms CatLib.QuantumGroup.oneDimensional_generators
#print axioms CatLib.QuantumGroup.oneDimensionalEquiv
#print axioms CatLib.QuantumGroup.card_oneDimensional
