/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:03:39 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylFactors
import CatLib.Modular.WZW.QuantumDatum

open CatLib QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl WZW
open scoped TensorProduct

section
variable {k ι : Type} [Field k] {D : Datum k ι} (X Y : WeightModule D)
  (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights) (i j : ι)
  (v : X.obj.V ⊗[k] Y.obj.V)

-- The first letter acts first among factors and last among the Weyl operators.
example : factors X Y hX hY [i,j] v =
    rootFactor X Y hX hY [i] j (simpleRootFactor X Y i v) := by
  rw [factors, factorsFrom, factorsFrom, factorsFrom, rootFactor_nil]
  rfl

example (x : X.obj.V) : word X hX [i,j] x = operator X i (operator X j x) := rfl

example (s : Half) (n : ℕ) :
    (word X hX [i]).conj (X.obj.ρ (dp D s j n)) = X.obj.ρ (reflectedDP D i s j n) :=
  word_conj_dp hX [i] s j n
end

-- A₂ longest word exchanges and negates the Dynkin coordinates.
example (k : ℕ) (a : Fin 2 → ℤ) :
    degree ((DynkinType.A 2).quantumDatum k) [0,1,0] a = ![-a 1, -a 0] := by
  funext i
  fin_cases i <;> simp [degree, reflectedDegree, DynkinType.quantumDatum, DynkinType.cartan, CartanMatrix.A] <;> ring

#print axioms word_conj_uniform
#print axioms rootVector_shift
#print axioms rootFactor_tmul
#print axioms rootFactor_symm_tmul
#print axioms factors_natural
#print axioms factors_proj
#print axioms factors_word_of_coboundary
