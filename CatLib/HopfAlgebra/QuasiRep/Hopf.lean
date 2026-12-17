/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:06:08 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.QuasiHopf
public import CatLib.HopfAlgebra.FiniteAntipode

/-! # Ordinary Hopf algebras as quasi-Hopf algebras (EGNO 5.13.2)

For the trivial associator the two triangle identities hold with α = β = 1.
The other two identities are exactly the ordinary antipode axioms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open HopfAlgebra QuasiBialgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- The ordinary antipode with both distinguished elements equal to one. -/
def QuasiAntipode.ofHopfAlgebra : QuasiAntipode (QuasiBialgebra.ofBialgebra k H) where
  S := antipodeAlgHomOp k H
  α := 1
  β := 1
  eval_identity x := by
    change contract (antipode k) (LinearMap.mulLeft k (1 : H)) (Coalgebra.comul x) =
      Coalgebra.counit (R := k) x • (1 : H)
    rw [LinearMap.mulLeft_one, Algebra.smul_def, mul_one]
    exact mul_antipode_rTensor_comul_apply x
  coeval_identity x := by
    change contract (LinearMap.mulRight k (1 : H)) (antipode k) (Coalgebra.comul x) =
      Coalgebra.counit (R := k) x • (1 : H)
    rw [LinearMap.mulRight_one, Algebra.smul_def, mul_one]
    exact mul_antipode_lTensor_comul_apply x
  triangle := by
    change contractThree (LinearMap.mulRight k (1 : H)) (antipode k)
      (LinearMap.mulLeft k (1 : H)) 1 = 1
    simp [Algebra.TensorProduct.one_def]
  triangle_inv := by
    change contractThree ((LinearMap.mulRight k (1 : H)).comp (antipode k))
      (LinearMap.mulRight k (1 : H)) (antipode k) 1 = 1
    simp [Algebra.TensorProduct.one_def]

/-- Bijectivity of the antipode is unchanged by passing to the opposite algebra. -/
theorem QuasiAntipode.ofHopfAlgebra_bijective (h : HasBijectiveAntipode k H) :
    Function.Bijective (QuasiAntipode.ofHopfAlgebra k H).S :=
  (MulOpposite.opLinearEquiv k (M := H)).bijective.comp h

/-- Every finite-dimensional Hopf algebra is quasi-Hopf in EGNO's sense. -/
theorem QuasiBialgebra.ofBialgebra_isQuasiHopf [FiniteDimensional k H] :
    (QuasiBialgebra.ofBialgebra k H).IsQuasiHopf :=
  ⟨QuasiAntipode.ofHopfAlgebra k H,
    QuasiAntipode.ofHopfAlgebra_bijective k H (finite_antipode_bijective k H)⟩

end CatLib
