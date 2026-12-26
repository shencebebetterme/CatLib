/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:43:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SimpleDimension
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRFactorizable
public import CatLib.HopfAlgebra.QuantumDouble.Semisimple
public import CatLib.HopfAlgebra.CosemisimpleCharZero
import CatLib.HopfAlgebra.DoubleInvolutory

/-! # Simple dimensions of both CatLib models of the quantum double

Use the explicit Drinfeld isomorphism for the reconstructed double, then
transport divisibility to the presentation by generators and relations.
This uses the ambient algebra's dimension only once.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Module
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "B" => reconstructed k H
local notation "P" => Presented k H
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Both conventions for the Drinfeld map give a factorizable double. -/
theorem factorizable : (quasitriangular k H).IsFactorizable :=
  (quasitriangular k H).isFactorizable_iff.mpr
    ⟨(quasitriangular k H).universalRMatrix, drinfeldMap_bijective k H⟩

variable [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H]

theorem simple_finrank_dvd (V : Type*) [AddCommGroup V] [Module k V] [Module (B) V]
    [IsScalarTower k (B) V] [IsSimpleModule (B) V] :
    finrank k V ∣ finrank k H := by
  have : IsSemisimpleRing (B) :=
    (presentationEquiv k H).toRingEquiv.isSemisimpleRing_iff.mp
      (isSemisimpleRing_double k H (IntegralPairing.cosemisimple_of_semisimple_charZero k H))
  have d := (quasitriangular k H).sq_simple_finrank_dvd V (factorizable k H)
  rw [finrank_reconstructed] at d
  exact (Nat.pow_dvd_pow_iff two_ne_zero).mp d

theorem simple_presented_finrank_dvd (V : Type*) [AddCommGroup V] [Module k V] [Module (P) V]
    [IsScalarTower k (P) V] [IsSimpleModule (P) V] :
    finrank k V ∣ finrank k H :=
  IsSimpleModule.finrank_dvd_of_surjective (presentationEquiv k H).symm.toAlgHom
    (presentationEquiv k H).symm.surjective
    (fun W _ _ _ _ _ => simple_finrank_dvd k H W) V inferInstance

end CatLib.QuantumDouble
