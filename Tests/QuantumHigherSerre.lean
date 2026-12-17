/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:52:30 +08:00
-/
import CatLib.HopfAlgebra.Quantum.HigherSerre
import CatLib.Modular.WZW.QuantumDatum

open CatLib CatLib.WZW QuantumGroup QuantumGroup.Lusztig

section
variable {K ι : Type} [Field K] (D : Datum K ι) {i j : ι}

example (s : Half) (hij : i ≠ j) (n : ℕ) :
    higherAdjoint D s i (n * D.mult i j) (dp D s j n) (n * D.mult i j + 1) = 0 :=
  higherSerre D s hij n _ (Nat.lt_succ_self _)
end

section
local notation "D" => DynkinType.G₂.quantumDatum 1

-- Order seven for the short root against the square of the long root.
example : higherAdjoint D .pos 1 6 (dp D .pos 0 2) 7 = 0 :=
  higherSerre D .pos (i := 1) (j := 0) (by decide) 2 7 (by decide)

-- A higher order at the long node, beyond the first zero of its local factorial.
example : higherAdjoint D .neg 0 5 (dp D .neg 1 5) 6 = 0 :=
  higherSerre D .neg (i := 0) (j := 1) (by decide) 5 6 (by decide)
end

#print axioms adString_product_zero
#print axioms adString_pow_zero
#print axioms integral_higherSerre
#print axioms higherSerre
