/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:57:59 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.Ribbon
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive
import CatLib.HopfAlgebra.Integral.Laws

/-! # The ribbon obstruction for a semisimple and cosemisimple algebra

A normalized integral of the dual forces the right distinguished
group-like to be one. Thus the two trivial roots solve the ribbon
criterion whenever the antipode is involutive. In characteristic zero
semisimplicity already suffices, even over a nonclosed field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open IntegralPairing Coalgebra HopfAlgebra WithConv
open scoped RingTheory.LinearMap TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace HopfModulus
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "ε" => Bialgebra.counitAlgHom k H

@[simp] theorem winding_counit (x : H) : winding (ε) x = x := by
  have e : (counit (R := k) : H →ₗ[k] k) ∘ₗ antipode k = counit :=
    LinearMap.ext counit_antipode
  change TensorProduct.lid k H
    ((counit (R := k) ∘ₗ antipode k).rTensor H (comul
      (TensorProduct.rid k H ((counit (R := k)).lTensor H (comul x))))) = x
  rw [e, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul,
    rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

variable (m : HopfModulus k H) [FiniteDimensional k H]

theorem groupLike_eq_one (hc : IsCosemisimpleCoalgebra k H) : m.groupLike = 1 := by
  have : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k _).symm
  have : IsArtinianRing D := IsArtinianRing.of_finite k D
  have : IsSemisimpleRing D :=
    (IsArtinianRing.isSemisimpleRing_iff_jacobson (R := D)).mpr hc.jacobson_eq_bot
  obtain ⟨L, hL, h1⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (dualCounit k H)
  obtain ⟨_, φ, hφ, right, h⟩ := m.groupLike_spec
  have nz : φ 1 ≠ 0 := by
    intro z
    have t := (right.convMul L.ofConv).symm.trans (hL (toConv φ))
    change L.ofConv 1 = 1 at h1
    change L.ofConv 1 • toConv φ = φ 1 • L at t
    rw [h1, one_smul, z, zero_smul] at t
    exact hφ (congrArg WithConv.ofConv t)
  have t : TensorProduct.rid k H (φ.lTensor H (comul 1)) = φ 1 • (m.groupLike : H) := h 1
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at t
  exact Units.ext ((smul_right_injective H nz) t.symm)

variable [IsSemisimpleRing H]

theorem hasRibbonRoot_of_involutive (hc : IsCosemisimpleCoalgebra k H)
    (hinv : Function.Involutive (antipode k (A := H))) : m.HasRibbonRoot := by
  refine ⟨1, ε, IsGroupLikeElem.one, ?_, ?_, ?_⟩
  · rw [m.groupLike_eq_one hc]
    exact one_mul _
  · rw [m.character_eq_counit]
    exact one_mul (1 : D)
  · intro x
    simp [hinv x]

theorem hasRibbonRoot [CharZero k] : m.HasRibbonRoot :=
  m.hasRibbonRoot_of_involutive (cosemisimple_of_semisimple_charZero k H)
    (fun x => DFunLike.congr_fun (antipode_sq_eq_one k H) x)

end HopfModulus

namespace QuantumDouble
universe u
variable (k H : Type u) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H]

theorem hasRibbon : Nonempty (quasitriangular k H).RibbonElement :=
  (ribbon_iff (default : HopfModulus k H)).mpr (HopfModulus.hasRibbonRoot _)

theorem hasRepRibbon : Nonempty (presentedQuasitriangular k H).RepRibbon :=
  (presented_repRibbon_iff (default : HopfModulus k H)).mpr (HopfModulus.hasRibbonRoot _)

end QuantumDouble
end CatLib
