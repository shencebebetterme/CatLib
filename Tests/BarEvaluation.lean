/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:14:30 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Endomorphisms of the ordinary tensor powers of a restriction -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
variable {G : Type*} [Ring G] [Bialgebra k G] (f : G →ₐc[k] H)

example (n : ℕ) :
    CategoryTheory.End (TensorNerve.power (pull (Ground k) f) n) ≃ₐ[k] centralizer f n :=
  (TensorNerve.endPower _ n k).symm.trans (restrictEquiv f n)

example : Cosimplicial.Tangent.AlgebraIso
    (TensorNerve.powerAlgebra (𝟭 (Modules k H)) k) (invariants (BialgHom.id k H)) :=
  powerIdentity k H

#print axioms ModuleObjects.Diagonal.Bar.power
#print axioms ModuleObjects.Diagonal.Bar.diagonal
#print axioms ModuleObjects.Diagonal.Bar.pair
#print axioms ModuleObjects.Diagonal.Bar.action
#print axioms ModuleObjects.Diagonal.Bar.action_pair
#print axioms ModuleObjects.Diagonal.Bar.action_diagonal
#print axioms ModuleObjects.Diagonal.Bar.representation
#print axioms ModuleObjects.Diagonal.Bar.representation_app
#print axioms ModuleObjects.Diagonal.Bar.representation_diagonal
#print axioms ModuleObjects.Diagonal.Bar.regular
#print axioms ModuleObjects.Diagonal.Bar.fromReg
#print axioms ModuleObjects.Diagonal.Bar.fromReg_one
#print axioms ModuleObjects.Diagonal.Bar.carrier
#print axioms ModuleObjects.Diagonal.Bar.vector
#print axioms ModuleObjects.Diagonal.Bar.action_vector
#print axioms ModuleObjects.Diagonal.Bar.generated
#print axioms ModuleObjects.Diagonal.Bar.read
#print axioms ModuleObjects.Diagonal.Bar.read_injective
#print axioms ModuleObjects.Diagonal.Bar.equiv
#print axioms ModuleObjects.Diagonal.Bar.equiv_app
#print axioms ModuleObjects.Diagonal.Bar.equiv_symm
#print axioms ModuleObjects.Diagonal.Bar.centralizer
#print axioms ModuleObjects.Diagonal.Bar.mem_centralizer
#print axioms ModuleObjects.Diagonal.Bar.in_range_iff
#print axioms ModuleObjects.Diagonal.Bar.restrictEquiv
#print axioms ModuleObjects.Diagonal.Bar.identityEquiv
#print axioms ModuleObjects.Diagonal.Bar.barAct
#print axioms ModuleObjects.Diagonal.Bar.restrictEquiv_act
#print axioms ModuleObjects.Diagonal.Bar.barAct_mem
#print axioms ModuleObjects.Diagonal.Bar.algebra
#print axioms ModuleObjects.Diagonal.Bar.invariants
#print axioms ModuleObjects.Diagonal.Bar.comparison
#print axioms ModuleObjects.Diagonal.Bar.powerComparison
#print axioms ModuleObjects.Diagonal.Bar.restriction
#print axioms ModuleObjects.Diagonal.Bar.powerRestriction
#print axioms ModuleObjects.Diagonal.Bar.powerIdentity
