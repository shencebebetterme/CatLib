/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proofs of the divisibility theorems of Etingof and Gelaki.
-/
public import CatLib.HopfAlgebra.DoubleFactorizable
public import CatLib.HopfAlgebra.DoubleInvolutory
public import CatLib.HopfAlgebra.DoubleToQuasitriangular
public import CatLib.HopfAlgebra.FactorizableDivisibility
public import CatLib.HopfAlgebra.LarsonRadford
public import CatLib.HopfAlgebra.Kaplansky
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
/-! # Proofs of the divisibility theorems of Etingof and Gelaki -/

namespace HopfAlgebra

open Module TensorProduct

universe u v w

-- the freeness instance found where the statements are stated
attribute [local instance high] Module.Free.of_divisionRing

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The dimension of a simple module of the Drinfeld double of a semisimple Hopf algebra `H`
divides the dimension of `H`, not only its square. -/
theorem finrank_simple_drinfeldDouble_dvd (V : Type w) [AddCommGroup V] [Module k V]
    [Module (Hopf.DrinfeldDouble k H) V] [IsScalarTower k (Hopf.DrinfeldDouble k H) V]
    (hV : IsSimpleModule (Hopf.DrinfeldDouble k H) V) : finrank k V ∣ finrank k H := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  have : Nontrivial H :=
    nontrivial_of_ne 1 0 fun h => by simpa using congrArg (Coalgebra.counit (R := k)) h
  have : IsSemisimpleRing (Hopf.DrinfeldDouble k H) :=
    Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS
      (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have h := (Hopf.DrinfeldDouble.isFactorizable_rMatrix k H).sq_finrank_dvd
    (Hopf.DrinfeldDouble.isInvolutory k H hS) V
  rw [Hopf.DrinfeldDouble.finrank_eq_sq] at h
  exact (Nat.pow_dvd_pow_iff two_ne_zero).1 h

/-- Proof of `HopfAlgebra.isOfFrobeniusType_of_isUniversalRMatrix`.

Route: the published proof pulls a simple module back along Drinfeld's surjection
`f ⊗ h ↦ (f ⊗ id)(R) h` from the double, which is `Hopf.IsUniversalRMatrix.doubleHom` with
`Hopf.IsUniversalRMatrix.doubleHom_surjective` and `IsSimpleModule.finrank_dvd_of_surjective`, and
applies the theorem on simple modules of the double,
`HopfAlgebra.finrank_simple_drinfeldDouble_dvd`. That theorem rests on
`Hopf.DrinfeldDouble.isFactorizable_rMatrix` (Drinfeld), `Hopf.isInvolutory_of_isSemisimpleRing`
(Larson and Radford), `Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory` (Radford),
`Hopf.DrinfeldDouble.isInvolutory` and `Hopf.IsFactorizable.sq_finrank_dvd`. Departures: the
category of modules is not shown to be modular and the Verlinde formula is not used. The scalars by
which the images of characters act in a block are algebraic integers because they span a finitely
generated subring (`Hopf.isIntegral_blockHom_contractSnd`, from
`Hopf.IsUniversalRMatrix.contractSnd_monodromy_convMul`). The orthogonality of the S-matrix is
replaced by that of block traces at a normalised integral
(`Hopf.convMul_blockTrace_antipode_apply`), applied to the trace form sent by the Drinfeld map to a
central idempotent (`Hopf.isIntegral_finrank_div_sq_block`). -/
theorem isOfFrobeniusType_of_isUniversalRMatrix_proved (R : H ⊗[k] H)
    (hR : Hopf.IsUniversalRMatrix k R) : Algebra.IsOfFrobeniusType k H := fun V _ _ _ _ hV =>
  IsSimpleModule.finrank_dvd_of_surjective hR.doubleHom hR.doubleHom_surjective
    (finrank_simple_drinfeldDouble_dvd k H) V hV

end HopfAlgebra
