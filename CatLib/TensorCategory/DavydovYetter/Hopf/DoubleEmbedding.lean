/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:09:41 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Double

/-! # The GHS dual inclusion is a Hopf algebra map
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H

attribute [local instance] hopfCop dualCopHopfAlgebra
local instance reverseHopf : HopfAlgebra k (A) := QuantumDouble.dualHopfAlgebra k (Coopposite H)

theorem toDoubleDual_pair (t : (A) ⊗[k] (A)) (x y : H) :
    dualPair k H (TensorProduct.map (toDoubleDual k H).toLinearMap
        (toDoubleDual k H).toLinearMap t) (x ⊗ₜ[k] y) =
      dualPair k (Coopposite H) t
        (Coopposite.of (antipode k x) ⊗ₜ[k] Coopposite.of (antipode k y)) := by
  induction t with
  | tmul f g =>
    rw [TensorProduct.map_tmul, dualPair_tmul, dualPair_tmul]
    rfl
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

theorem toDoubleDual_comul (f : A) :
    TensorProduct.map (toDoubleDual k H).toLinearMap (toDoubleDual k H).toLinearMap
        (comul (R := k) f) = comul (R := k) (toDoubleDual k H f) := by
  apply (dualPair k H).injective
  apply TensorProduct.ext'
  intro x y
  rw [toDoubleDual_pair, reverse_comul, dualCop_comul, dualCopComul_apply, toDoubleDual_apply,
    dualAntipode_apply, antipode_mul_antidistrib]
  rfl

/-- The opposite-algebra dual of GHS and the coopposite-coalgebra dual
of EGNO agree as Hopf algebras via the transpose of the antipode. -/
def toDoubleBialgebra : (A) →ₐc[k] D :=
  BialgHom.ofAlgHom (toDoubleDual k H).toAlgHom
    (AlgHom.ext fun f => by
      change (dualAntipode k H (show D from f)).ofConv 1 = (show D from f).ofConv 1
      rw [dualAntipode_apply, antipode_one])
    (AlgHom.ext (toDoubleDual_comul k H))

/-- The second Hopf subalgebra of the double in GHS §4.2. -/
def ofReverseBialgebra : (A) →ₐc[k] B := (ofDualBialgebra k H).comp (toDoubleBialgebra k H)

@[simp] theorem ofReverseBialgebra_apply (f : A) :
    ofReverseBialgebra k H f = ofReverse k H f := rfl

end CatLib.DavydovYetter.Hopf
