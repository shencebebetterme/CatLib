/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:45:37 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The coface and codegeneracy formulas in tensor coordinates -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open CatLib.BimodulePowers
open scoped CatLib.BimoduleCenter
variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (n : ℕ)

example : Cosimplicial.Tangent.AlgebraIso (BimodulePowers.algebra k R)
    (TensorNerve.powerAlgebra (𝟭 (BimodulePowers.Modules k R)) k) := powerComparison k R

example (x : Fin (n+1) → R) (i : Fin (n+2)) :
    insertAlg k R i (pureTensor k x) = pureTensor k (i.insertNth 1 x) := insertAlg_pure i x

example (a b : R) (p : power k R n) :
    combine k R 0 (BimodulePowers.join a (BimodulePowers.join b p)) =
      BimodulePowers.join (a*b) p := combine_first a b p

#print axioms BimodulePowers.contract
#print axioms BimodulePowers.contract_join
#print axioms BimodulePowers.contract_id
#print axioms BimodulePowers.push
#print axioms BimodulePowers.push_join
#print axioms BimodulePowers.push_slot
#print axioms BimodulePowers.Coordinates
#print axioms BimodulePowers.Coordinates.restrict
#print axioms BimodulePowers.glue_extend
#print axioms BimodulePowers.initial_first
#print axioms BimodulePowers.initial_mul
#print axioms BimodulePowers.Coordinates.addVertex
#print axioms BimodulePowers.labels_carrier
#print axioms BimodulePowers.standard_total
#print axioms BimodulePowers.Coordinates.realize
#print axioms BimodulePowers.specialization
#print axioms BimodulePowers.Coordinates.evaluate
#print axioms BimodulePowers.Coordinates.evaluate_act
#print axioms BimodulePowers.value_act
#print axioms BimodulePowers.centreMap_val
#print axioms BimodulePowers.push_central
#print axioms BimodulePowers.algebra
#print axioms BimodulePowers.commutative
#print axioms BimodulePowers.comparison
#print axioms BimodulePowers.powerComparison
#print axioms BimodulePowers.powerComparison_app
#print axioms BimodulePowers.insertAlg
#print axioms BimodulePowers.insertAlg_slot
#print axioms BimodulePowers.face
#print axioms BimodulePowers.pureTensor
#print axioms BimodulePowers.pure_induction
#print axioms BimodulePowers.insertAlg_pure
#print axioms BimodulePowers.face_pure
#print axioms BimodulePowers.combine_first
#print axioms BimodulePowers.merge_at
#print axioms BimodulePowers.combine_pure
#print axioms BimodulePowers.degeneracy
#print axioms BimodulePowers.degeneracy_pure
