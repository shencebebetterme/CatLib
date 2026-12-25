/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:45:37 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Specializing the identity tensor powers on free bimodules -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open CatLib.BimodulePowers
open scoped CatLib.BimoduleCenter
variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (n : ℕ)

example : centre k R n ≃ₐ[k] End (TensorNerve.power (𝟭 (BimodulePowers.Modules k R)) n) :=
  powerEquiv k R n

example (t : Operators k R n) (X : Fin n → BimodulePowers.Modules k R) (x : raw X) :
    underlying (t.asHom.app X) (BimodulePowers.π X x) =
      BimodulePowers.π X (act X (value t) x) := recover t X x

example (t : Operators k R n) : value t ∈ centre k R n := value_central t

#print axioms BimodulePowers.power
#print axioms BimodulePowers.centre
#print axioms BimodulePowers.slot
#print axioms BimodulePowers.generate
#print axioms BimodulePowers.central_iff
#print axioms BimodulePowers.word
#print axioms BimodulePowers.raw
#print axioms BimodulePowers.π_surjective
#print axioms BimodulePowers.π_natural
#print axioms BimodulePowers.act
#print axioms BimodulePowers.act_join
#print axioms BimodulePowers.act_natural
#print axioms BimodulePowers.π_first
#print axioms BimodulePowers.rightAt
#print axioms BimodulePowers.π_last
#print axioms BimodulePowers.rightAt_act
#print axioms BimodulePowers.Balanced
#print axioms BimodulePowers.π_balanced
#print axioms BimodulePowers.Balanced.factors
#print axioms BimodulePowers.Balanced.lift_π
#print axioms BimodulePowers.balanced_iff
#print axioms BimodulePowers.action_π
#print axioms BimodulePowers.action_natural
#print axioms BimodulePowers.onWords
#print axioms BimodulePowers.onWords_apply
#print axioms BimodulePowers.sample
#print axioms BimodulePowers.origin
#print axioms BimodulePowers.carrier
#print axioms BimodulePowers.carrier_act
#print axioms BimodulePowers.value
#print axioms BimodulePowers.value_onWords
#print axioms BimodulePowers.generated
#print axioms BimodulePowers.recover
#print axioms BimodulePowers.value_central
#print axioms BimodulePowers.onWords_value
#print axioms BimodulePowers.tupleEquiv
#print axioms BimodulePowers.diagramEquiv
#print axioms BimodulePowers.diagramEquiv_symm
#print axioms BimodulePowers.powerEquiv
#print axioms BimodulePowers.powerEquiv_app
