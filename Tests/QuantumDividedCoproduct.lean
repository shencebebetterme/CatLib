import CatLib.HopfAlgebra.Quantum.DividedPowerSpecialization

/-! # Integral and specialized divided-power coproducts -/

open CatLib.QuantumGroup Lusztig TensorProduct
noncomputable section
variable {k ι : Type*} [Field k] (D : Datum k ι)

example (s : Half) (i : ι) (n : ℕ) :
    tensorMap D (deltaPower D s i n) = coproduct (generic D) (divided D s i n) :=
  tensorMap_deltaPower D s i n

variable [CharZero k]

example (x : integral D) (z : integral D ⊗[Coeff] integral D)
    (h : tensorMap D z = coproduct (generic D) x.val) :
    specializedCoproduct D (specialize D x) = specializeTensor D z :=
  (specializedCoproduct_apply D x).trans (deltaOnIntegral_eq D x z h)

example (s : Half) (i : ι) (n : ℕ) :
    specializedCoproduct D (dp D s i n) = specializeTensor D (deltaPower D s i n) :=
  (specializedCoproduct_apply D _).trans (deltaOnIntegral_eq D _ _ (tensorMap_deltaPower D s i n))

#print axioms tensorMap_deltaPower
#print axioms coproduct_integral
#print axioms tensorMap_torsion
#print axioms specializedCoproduct
#print axioms specializedCoproduct_dp
