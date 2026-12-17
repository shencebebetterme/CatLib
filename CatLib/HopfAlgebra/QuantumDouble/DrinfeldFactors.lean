/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:37:33 +08:00
-/
module

public import CatLib.HopfAlgebra.GroupLikeTensor
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import CatLib.HopfAlgebra.QuantumDouble.UniversalR
public import CatLib.HopfAlgebra.Quantum.DrinfeldGrouplike

/-! # The two distinguished grouplikes in the quantum double

The ordered normal form is a coalgebra isomorphism. Its two partial
counits extract the unique grouplike factors of Drinfeld's element g.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open Coalgebra TensorProduct WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
attribute [local instance] dualCopHopfAlgebra
local notation "q" => quasitriangular k H

def orderedCoalgHom : (H ⊗[k] D) →ₗc[k] B :=
  (Bialgebra.mulCoalgHom k (B)).comp
    (Coalgebra.TensorProduct.map (ofBialgebra k H).toCoalgHom (ofDualBialgebra k H).toCoalgHom)

theorem orderedCoalgHom_eq : (orderedCoalgHom k H).toLinearMap = ordered k H :=
  TensorProduct.ext' fun _ _ => rfl

def orderedCoalgEquiv : (H ⊗[k] D) ≃ₗc[k] B :=
  CoalgEquiv.ofBijective (f := orderedCoalgHom k H) <| by
    change Function.Bijective (orderedCoalgHom k H).toLinearMap
    rw [orderedCoalgHom_eq]
    exact ordered_bijective k H

/-- Ordered tensor coordinates of the grouplike of the double. -/
def drinfeldCoordinates : H ⊗[k] D := (orderedCoalgEquiv k H).symm (q).drinfeldG.val

theorem drinfeldCoordinates_groupLike : IsGroupLikeElem k (drinfeldCoordinates k H) :=
  (q).drinfeldG_groupLike_of_finiteDimensional.map (orderedCoalgEquiv k H).symm

/-- The H factor of g in EGNO's ordered coordinates. -/
def drinfeldDistinguished : GroupLike k H :=
  ⟨_,(drinfeldCoordinates_groupLike k H).map GroupLikeTensor.first⟩

/-- The distinguished character α. Its inverse occurs in g = a ⊗ α⁻¹. -/
def drinfeldCharacter : GroupLike k D :=
  (⟨_,(drinfeldCoordinates_groupLike k H).map GroupLikeTensor.second⟩ : GroupLike k D)⁻¹

theorem drinfeldG_factors :
    (q).drinfeldG.val = ofAlgebra k H (drinfeldDistinguished k H).val *
      ofDual k H ((drinfeldCharacter k H)⁻¹).val := by
  let d : GroupLike k D := ⟨_,(drinfeldCoordinates_groupLike k H).map GroupLikeTensor.second⟩
  have hd : ((drinfeldCharacter k H)⁻¹).val = d.val := congrArg GroupLike.val (inv_inv d)
  rw [hd]
  have e := congrArg (orderedCoalgEquiv k H) (GroupLikeTensor.eq_tmul (drinfeldCoordinates_groupLike k H))
  exact ((orderedCoalgEquiv k H).apply_symm_apply _).symm.trans e

/-- A grouplike of the coopposite dual is an ordinary algebra character. -/
def characterAlgHom (χ : GroupLike k D) : H →ₐ[k] k :=
  AlgHom.ofLinearMap χ.val.ofConv χ.isGroupLikeElem_val.counit_eq_one (fun x y => by
    have e := dualCopComul_apply k H χ.val y x
    rw [← dualCop_comul, χ.isGroupLikeElem_val.comul_eq_tmul_self, dualPair_tmul] at e
    exact e.symm.trans (mul_comm ..))

end CatLib.QuantumDouble
