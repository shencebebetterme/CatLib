/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:52:28 +08:00
-/
module

public import CatLib.HopfAlgebra.IntegralPairingRight
public import CatLib.HopfAlgebra.QuantumDouble.SemisimpleIntegrals
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.HopfAlgebra.CosemisimpleCharZero

/-! # The fourth antipode of a semisimple and cosemisimple Hopf algebra

A normalized integral of the dual is invariant under the antipode. Reversing
the Nakayama identity with this symmetry identifies the square of the Nakayama
automorphism with the identity, by nondegeneracy of the integral pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module Coalgebra HopfAlgebra WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "S" => antipode k (A := H)
local notation "ε" => Bialgebra.counitAlgHom k H

/-- When the dual algebra is semisimple, the normalized integral functional
is invariant under the antipode. -/
theorem normalized_dualIntegral_antipode [IsSemisimpleRing D] {L : D}
    (hL : L ∈ leftIntegrals (dualCounit k H)) (norm : dualCounit k H L = 1) (x : H) :
    L.ofConv (S x) = L.ofConv x := by
  let := QuantumDouble.dualHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Dual k H)).symm
  let εD := Bialgebra.counitAlgHom k D
  have right : L ∈ rightIntegrals εD := (hasCoincidentIntegrals_of_isSemisimpleRing εD).le hL
  have left := antipode_mem_left k D right
  have n : εD (antipode k L) = 1 := (counit_antipode L).trans norm
  have eq := (left L).symm.trans (right (antipode k L))
  rw [show εD L = 1 from norm, n, one_smul, one_smul] at eq
  exact congrArg (fun f : D => f.ofConv x) eq

/-- The fourth antipode is the identity whenever the algebra and the dual
algebra are semisimple. No restriction on the characteristic is needed. -/
theorem antipode_four_of_semisimple_dual [IsSemisimpleRing H] [IsSemisimpleRing D] :
    (S)^4 = 1 := by
  obtain ⟨L,hL,norm⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (dualCounit k H)
  have nz : L ≠ 0 := fun h => zero_ne_one (by simpa only [h,map_zero] using norm)
  have inv := normalized_dualIntegral_antipode k H hL norm
  have nak := nakayama_of_coincident k H (hasCoincidentIntegrals_of_isSemisimpleRing ε) hL
  apply LinearMap.ext
  intro x
  apply (form_bijective k H hL nz).injective
  refine LinearMap.ext fun y => ?_
  change L.ofConv (y * (S) ((S) ((S) ((S) x)))) = L.ofConv (y * x)
  calc
    _ = L.ofConv ((S) ((S) x) * y) := nak _ _
    _ = L.ofConv ((S) y * (S) ((S) ((S) x))) := by rw [← antipode_mul_antidistrib,inv]
    _ = L.ofConv ((S) x * (S) y) := nak _ _
    _ = _ := by rw [← antipode_mul_antidistrib,inv]

/-- In characteristic zero semisimplicity of the original Hopf algebra suffices. -/
theorem antipode_four_of_semisimple_charZero [CharZero k] [IsSemisimpleRing H] :
    (S)^4 = 1 := by
  let := ((semisimple_iff_trace_antipode_sq_ne_zero k H).mpr
    ((larson_radford k H).mp ⟨inferInstance,cosemisimple_of_semisimple_charZero k H⟩)).2
  exact antipode_four_of_semisimple_dual k H

end CatLib.IntegralPairing
