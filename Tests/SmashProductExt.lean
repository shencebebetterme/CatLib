/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:33:38 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Canonical smash product algebras for a quasitriangular Hopf algebra -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open LeftActionModules LeftActionModules.Braided FiniteModuleRep SmashProductPresentation
attribute [local instance] SmashProductPresentation.productRigid LeftActionModules.rightAction
open scoped MonoidalRightAction
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

example (q : QuasitriangularStructure k H)
    (A B : FiniteModuleRep k H) [MonObj A] [MonObj B]
    (V V' : LeftActionModules (FiniteModuleRep k H) A)
    (W W' : LeftActionModules (FiniteModuleRep k H) B) (n : ℕ) :
    letI := FiniteModuleRep.braidedCategory q
    letI := finiteTensorCategory (finite_antipode_bijective k H)
    let w := canonical (A ⊗ B)
    let s := canonical A
    CatLib.Bar.relativeExt (pairAdjunction (canonical B) w)
      (w.extend ((product A B).obj (V,W))) k (w.extend ((product A B).obj (V',W'))) n ≃ₗ[k]
      CatLib.Bar.relativeExt s.adjunction (s.extend V) k
        (s.extend (V' ⊙ᵣ (internalHom_exists B k W W').choose)) n := by
  let := FiniteModuleRep.braidedCategory q
  exact smashExtFinite (canonical A) (canonical B) (canonical (A ⊗ B)) V V' W W' n

#print axioms CatLib.Bar.changeBothIso
#print axioms SmashProductPresentation.smash
#print axioms SmashProductPresentation.canonical
#print axioms SmashProductPresentation.map_left
#print axioms SmashProductPresentation.map_right
#print axioms SmashProductPresentation.square
#print axioms SmashProductPresentation.adjunction
#print axioms SmashProductPresentation.extEquiv
#print axioms SmashProductPresentation.pairAdjunction
#print axioms SmashProductPresentation.pairExt
#print axioms SmashProductPresentation.smashExt
#print axioms SmashProductPresentation.smashExtFinite
#print axioms LeftActionModules.Braided.swap
#print axioms SmashProductPresentation.covariance
#print axioms SmashProductPresentation.homEquiv
#print axioms SmashProductPresentation.hom_action
