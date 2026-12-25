/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:45:37 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The free bimodule and the direction of the adjunction -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open CatLib.BimodulePowers
open scoped CatLib.BimoduleCenter TensorProduct
variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

example : Projective (BimodulePowers.free k R) ∧ IsSeparator (BimodulePowers.free k R) :=
  projective_generator k R

example (a b p q : R) :
    underlying (freeEnd k R (MulOpposite.op a ⊗ₜ[k] b)).asHom (p ⊗ₜ[k] q) =
      (p * a) ⊗ₜ[k] (b * q) := freeEnd_tmul a b p q

example [Nontrivial k] :
    ¬ Nonempty (BimodulePowers.forget k (Polynomial k) ⊣ BimodulePowers.induce k (Polynomial k)) :=
  Reverse.polynomial k

#print axioms BimodulePowers.Modules
#print axioms BimodulePowers.left
#print axioms BimodulePowers.right
#print axioms BimodulePowers.middle
#print axioms BimodulePowers.ofLinear
#print axioms BimodulePowers.project_surjective
#print axioms BimodulePowers.pair
#print axioms BimodulePowers.balanced
#print axioms BimodulePowers.left_pair
#print axioms BimodulePowers.right_pair
#print axioms BimodulePowers.reassociate
#print axioms BimodulePowers.factors
#print axioms BimodulePowers.desc_pair
#print axioms BimodulePowers.free
#print axioms BimodulePowers.generator
#print axioms BimodulePowers.front
#print axioms BimodulePowers.front_tmul
#print axioms BimodulePowers.onGenerator_apply
#print axioms BimodulePowers.freeHom
#print axioms BimodulePowers.freeEnd
#print axioms BimodulePowers.freeEnd_tmul
#print axioms BimodulePowers.freeAdjunction
#print axioms BimodulePowers.freeAdjunction_unit
#print axioms BimodulePowers.freeAdjunction_counit
#print axioms BimodulePowers.underlying_surjective
#print axioms BimodulePowers.projective_generator
#print axioms BimodulePowers.Reverse.contract
#print axioms BimodulePowers.Reverse.finite_projective
#print axioms BimodulePowers.Reverse.polynomial
