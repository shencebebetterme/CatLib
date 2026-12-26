/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:40:49 +08:00
-/
module

public import CatLib.QuantumTopology.RMatrix
public import CatLib.HopfAlgebra.Quantum.Factorizability
public import Canon.Hopf.Ribbon
public import Canon.RingTheory.HopfAlgebra.Kaplansky
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs

/-! # Divisibility for simple modules over quasitriangular Hopf algebras

In the factorizable case the *square* of each simple dimension divides
the dimension of the algebra. For a general universal R-matrix the
surjection from the Drinfeld double gives ordinary divisibility.
See R629–630 of quantum-topology.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorProduct Module
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

theorem firstLeg_comm_apply (t : H ⊗[k] H) (f : Dual k H) :
    firstLeg (Algebra.TensorProduct.comm k H H t) f =
      TensorProduct.rid k H (f.lTensor H t) := by
  induction t with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

variable [FiniteDimensional k H] (q : QuasitriangularStructure k H)

/-- Evaluating the other tensor factor gives the transpose map. -/
theorem isFactorizable_iff :
    q.IsFactorizable ↔ Hopf.IsFactorizable k q.R.val := by
  have eq : ⇑(firstLeg (q.R.val * q.flipped.val)) = fun f : Dual k H =>
      TensorProduct.rid k H (f.lTensor H (TensorProduct.comm k H H q.R.val * q.R.val)) := by
    rw [← q.monodromy_flip]
    exact funext (firstLeg_comm_apply _)
  rw [q.factorizable_iff, eq]
  exact ⟨fun h => ⟨q.universalRMatrix, h⟩, fun h => h.bijective⟩

variable [CharZero k] [IsAlgClosed k] [IsSemisimpleRing H]

include q in
theorem frobeniusType : Algebra.IsOfFrobeniusType k H :=
  HopfAlgebra.isOfFrobeniusType_of_isUniversalRMatrix_proved k H q.R.val q.universalRMatrix

variable (V : Type*) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [IsSimpleModule H V]

include q in
/-- Kaplansky's divisibility for simple modules in any universe. -/
theorem simple_finrank_dvd : finrank k V ∣ finrank k H :=
  IsSimpleModule.finrank_dvd_of_surjective q.universalRMatrix.doubleHom
    q.universalRMatrix.doubleHom_surjective
    (HopfAlgebra.finrank_simple_drinfeldDouble_dvd k H) V inferInstance

/-- The stronger bound for a factorizable R-matrix. -/
theorem sq_simple_finrank_dvd (h : q.IsFactorizable) : finrank k V ^ 2 ∣ finrank k H :=
  (q.isFactorizable_iff.mp h).sq_finrank_dvd (Hopf.isInvolutory_of_isSemisimpleRing k H) V

end CatLib.QuasitriangularStructure
