/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:22:56 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Integral
public import CatLib.HopfAlgebra.QuantumDouble.IntegralRotation
public import CatLib.HopfAlgebra.QuantumDouble.SemisimpleIntegrals
public import CatLib.HopfAlgebra.QuantumDouble.Presented
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.HopfAlgebra.Cosemisimple

/-!
# Semisimplicity of the quantum double (EGNO 7.18.15)

In finite dimension cosemisimplicity is semisimplicity of the convolution
dual. Its integral spaces then coincide. Multiplying normalized integrals
of the two factors gives a normalized left integral of the double.
We apply Maschke's theorem and transport the conclusion to the presentation
of Definition 7.14.5. The argument works in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module Coalgebra IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Dual k H)

/-- If the dual is unimodular then the ordered product of left integrals
of the factors is a left integral of the quantum double. -/
theorem leftIntegral_product (unimodular : HasCoincidentIntegrals (dualCounit k H))
    {I : H} {L : D} (hI : I ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (hL : L ∈ leftIntegrals (dualCounit k H)) :
    ofAlgebra k H I * ofDual k H L ∈
      leftIntegrals (Bialgebra.counitAlgHom k (reconstructed k H)) :=
  leftIntegral_of_rotation k H hI (comul_leftIntegral k H unimodular hI) hL

variable [IsSemisimpleRing H]

section Dual
variable [IsSemisimpleRing (WithConv (Dual k H))]

/-- EGNO 7.18.15 for the double reconstructed from the center. -/
theorem isSemisimpleRing_reconstructed : IsSemisimpleRing (reconstructed k H) := by
  obtain ⟨I, hI, hi⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing
    (Bialgebra.counitAlgHom k H)
  obtain ⟨L, hL, hl⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (dualCounit k H)
  have h := leftIntegral_product k H (hasCoincidentIntegrals_of_isSemisimpleRing _) hI hL
  let aug := Bialgebra.counitAlgHom k (reconstructed k H)
  have norm : aug (ofAlgebra k H I * ofDual k H L) = 1 := by
    change counit (R := k) (ofAlgebra k H I * ofDual k H L) = 1
    change counit (R := k) I = 1 at hi
    change L.ofConv 1 = 1 at hl
    rw [counit_integral_product, hi, hl, one_mul]
  have hn : ofAlgebra k H I * ofDual k H L ≠ 0 := fun z => zero_ne_one (by
    simpa only [z, map_zero] using norm)
  exact ((QuasiBialgebra.ofBialgebra_isQuasiHopf k (reconstructed k H)).semisimple_iff_counit_ne_zero
    h hn).mpr (show aug _ ≠ 0 from norm.trans_ne one_ne_zero)

/-- EGNO 7.18.15 for the algebra with the generators and relations of (7.46). -/
theorem isSemisimpleRing_presented : IsSemisimpleRing (Presented k H) :=
  (presentationEquiv k H).toRingEquiv.isSemisimpleRing_iff.mpr (isSemisimpleRing_reconstructed k H)

end Dual

/-- EGNO 7.18.15 with the coalgebra hypothesis stated directly, without
any characteristic or splitting-field assumption. -/
theorem isSemisimpleRing_double (hc : IsCosemisimpleCoalgebra k H) :
    IsSemisimpleRing (Presented k H) := by
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  let : IsArtinianRing D := IsArtinianRing.of_finite k D
  let : IsSemisimpleRing D :=
    (IsArtinianRing.isSemisimpleRing_iff_jacobson (R := D)).mpr hc.jacobson_eq_bot
  exact isSemisimpleRing_presented k H

end CatLib.QuantumDouble
