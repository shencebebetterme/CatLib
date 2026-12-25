/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:14:30 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The grouplikes that act on modules by module homomorphisms -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]

example (a : Hˣ) : a ∈ relativeGroupLikes (BialgHom.id k H) ↔
    IsGroupLikeElem k a.val ∧ ∀ h : H, Commute h a.val :=
  mem_relativeGroupLikes (BialgHom.id k H) a

example : Cosimplicial.CohomologyGroup
    (TensorNerve.group_one_commutative (ModuleObjects.forget k H (Ground k)))
      (m := 0) (le_refl 1) ≃* groupLikes k H := powerHOne k H

#print axioms ModuleObjects.Diagonal.Bar.commutative
#print axioms ModuleObjects.Diagonal.Bar.commutative_id
#print axioms ModuleObjects.Diagonal.Bar.groupComparison
#print axioms ModuleObjects.Diagonal.Bar.unary_one
#print axioms ModuleObjects.Diagonal.Bar.unary_product
#print axioms ModuleObjects.Diagonal.Bar.groupLike_iff
#print axioms ModuleObjects.Diagonal.Bar.groupLikes
#print axioms ModuleObjects.Diagonal.Bar.unary_cycle
#print axioms ModuleObjects.Diagonal.Bar.unaryCycles
#print axioms ModuleObjects.Diagonal.Bar.boundary_bot
#print axioms ModuleObjects.Diagonal.Bar.hOne
#print axioms ModuleObjects.Diagonal.Bar.powerHOne
#print axioms ModuleObjects.Diagonal.Bar.embed
#print axioms ModuleObjects.Diagonal.Bar.in_embed
#print axioms ModuleObjects.Diagonal.Bar.restrictGroup
#print axioms ModuleObjects.Diagonal.Bar.invariantBoundary_bot
#print axioms ModuleObjects.Diagonal.Bar.mem_relativeGroupLikes
#print axioms ModuleObjects.Diagonal.Bar.restrictHOne
#print axioms ModuleObjects.Diagonal.Bar.identityHOne
