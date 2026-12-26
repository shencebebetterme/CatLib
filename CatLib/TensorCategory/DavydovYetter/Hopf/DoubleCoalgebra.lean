/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:34:32 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleRepresentation
public import Mathlib.RingTheory.Coalgebra.Equiv

/-! # The product and coalgebra of the double in FGS §5.2
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual

attribute [local instance] hopfCop dualCopHopfAlgebra
attribute [local instance] reverseHopf

variable {ι : Type*} {κ : ι → Type*}

/-- Multiplication in the tensor coordinates of the double. -/
theorem doubleSpace_mul (p q : A) (h g : H) (r : Coalgebra.Repr k h ι)
    (s : ∀ i, Coalgebra.Repr k (r.right i) (κ i)) :
    doubleSpace k H (p ⊗ₜ[k] h) * doubleSpace k H (q ⊗ₜ[k] g) =
      doubleSpace k H (∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (p * translate k H q (r.left i) ((s i).right j)) ⊗ₜ[k] ((s i).left j * g)) := by
  rw [doubleSpace_tmul, doubleSpace_tmul, mul_assoc, ← mul_assoc (ofAlgebra k H h),
    doubleCross k H q h r s]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, doubleSpace_tmul, map_mul, mul_assoc]

def doubleSpaceMap : (A) ⊗[k] H →ₗc[k] B :=
  (Bialgebra.mulCoalgHom k (B)).comp (Coalgebra.TensorProduct.map
    (ofReverseBialgebra k H).toCoalgHom (ofBialgebra k H).toCoalgHom)

theorem doubleSpaceMap_apply (x : (A) ⊗[k] H) :
    doubleSpaceMap k H x = doubleSpace k H x := by
  induction x with
  | tmul p h =>
    rw [doubleSpace_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The dual-first normal form has precisely the tensor product coalgebra. -/
def doubleCoalgebra : (A) ⊗[k] H ≃ₗc[k] B :=
  CoalgEquiv.ofBijective (f := doubleSpaceMap k H) (by
    rw [show ⇑(doubleSpaceMap k H) = ⇑(doubleSpace k H) from funext (doubleSpaceMap_apply k H)]
    exact (doubleSpace k H).bijective)

@[simp] theorem doubleCoalgebra_apply (x : (A) ⊗[k] H) :
    doubleCoalgebra k H x = doubleSpace k H x := doubleSpaceMap_apply k H x

end CatLib.DavydovYetter.Hopf
