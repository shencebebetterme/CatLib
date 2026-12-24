/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:14:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Bosonization.Projection

/-! # Convolution factorization and the antipode of the bosonization -/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld.Bosonization
open Coalgebra OrderedPresentation
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H V : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring V] [Algebra k V] [Coalgebra k V] (b : BraidedHopfAlgebra k H V)

local notation "A" => Smash b

open WithConv
local notation "E" => WithConv (Smash b →ₗ[k] Smash b)

/-- The two factors of the identity in the convolution algebra. -/
def braidedUnit : (E)ˣ :=
  let f := ((j b).convPostcomp (C := A)).comp ((forget b).convPrecomp («A» := V))
  Units.map f.toMonoidHom
    ⟨toConv LinearMap.id,toConv b.antipode,b.id_mul_antipode,b.antipode_mul_id⟩

def baseUnit : (E)ˣ :=
  let f := ((i b).convPostcomp (C := A)).comp ((projection b).toCoalgHom.convPrecomp («A» := H))
  Units.map f.toMonoidHom
    ⟨toConv LinearMap.id,toConv (HopfAlgebra.antipode k),
      LinearMap.id_mul_antipode,LinearMap.antipode_mul_id⟩

theorem factor :
    (↑(braidedUnit b * baseUnit b) : E) = toConv LinearMap.id := by
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  change LinearMap.mul' k (A) (TensorProduct.map ((j b).toLinearMap ∘ₗ p b)
    ((i b).toLinearMap ∘ₗ (π b).toLinearMap) (comul a)) = a
  rw [← TensorProduct.map_map]
  exact (normal b).symm_apply_apply a

instance hopf : HopfAlgebra k (Smash b) :=
  HopfAlgebra.ofConvInverse (↑((braidedUnit b * baseUnit b)⁻¹) : E).ofConv
    (by rw [← factor]; exact Units.inv_mul _) (by rw [← factor]; exact Units.mul_inv _)

theorem cancel_base :
    (↑(baseUnit b) : E) * toConv (HopfAlgebra.antipode k) =
      (↑((braidedUnit b)⁻¹) : E) := by
  change (↑(baseUnit b) : E) * ↑((braidedUnit b * baseUnit b)⁻¹) = _
  rw [← Units.val_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

theorem antipode_j (x : V) :
    j b (b.antipode x) =
    LinearMap.mul' k (A) (TensorProduct.map (i b).toLinearMap
      (HopfAlgebra.antipode k ∘ₗ (j b).toLinearMap) (b.coaction.coact x)) := by
  have e := congrArg (fun f : E => f.ofConv (j b x)) (cancel_base b).symm
  change j b (b.antipode (p b (j b x))) =
    LinearMap.mul' k (A) (TensorProduct.map ((i b).toLinearMap ∘ₗ (π b).toLinearMap)
      (HopfAlgebra.antipode k) (coproduct b (j b x))) at e
  rw [p_j,← LinearMap.map_rTensor,π_first_j,LinearMap.map_lTensor] at e
  exact e

end CatLib.YetterDrinfeld.Bosonization
