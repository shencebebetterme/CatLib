/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:35:40 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.WeakFieldDimensions

/-! # A second proof of the quasi-Hopf degree bound from the fusion table

This argument works in the original representation category over an
algebraically closed field. Only its multiplicities and its positive
dimension function are transferred to a complex category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Module
set_option synthInstance.maxSize 4096

variable {k H : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Ring H] [Algebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    {Q : QuasiBialgebra k H}

theorem quasi_degree (spec : Palcoux.Proposition41) (q : Q.IsQuasiHopf)
    (V : FiniteModuleRep k H) [Simple V] : finrank k V.V ∣ finrank k H := by
  obtain ⟨s,bij⟩ := q
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := s.rigidCategory bij
  let := Q.monoidalLinear
  let := QuasiBialgebra.IsQuasiHopf.fusion s bij
  exact degree_dvd k spec V (QuasiBialgebra.IsQuasiHopf.fusion_rank s bij V)
    (QuasiBialgebra.IsQuasiHopf.fusion_dimension s bij)

end CatLib.Frobenius.Fields
