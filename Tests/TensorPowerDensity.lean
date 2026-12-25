/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:45:19 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Unique extension from ground inputs without requiring exactness on the right -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects ModuleObjects.Balanced ModuleObjects.Density TensorNerve
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped TensorProduct
variable (k K : Type*) [CommRing k] [CommRing K] [Algebra k K]
  [Module.Finite k K] [Module.Projective k K]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] [PreservesFiniteColimits F]

example (H G : ModuleObjects k K C ⥤ ModuleObjects k K D)
    [H.Additive] [G.Additive] [PreservesScalars H] [PreservesScalars G]
    [PreservesFiniteColimits H] (n : ℕ) :
    Function.Bijective (pre (Diagram.map (extension k K C) (Fin (n+1)))
      (total H (Fin (n+1))) (total G (Fin (n+1)))) := pre_total n H G

example {J : Type*} [Category* J] (T : J ⥤ C) :
    K ⊗[k] End T ≃ₐ[k] End (T ⋙ extension k K C) := freeBase k K T

#print axioms ModuleObjects.Density.split
#print axioms ModuleObjects.Density.presentation
#print axioms ModuleObjects.Density.image
#print axioms ModuleObjects.Density.mul_commutes
#print axioms ModuleObjects.Density.expand
#print axioms ModuleObjects.Density.PreservesScalars
#print axioms ModuleObjects.Density.all_maps
#print axioms ModuleObjects.Density.descend
#print axioms ModuleObjects.Density.descend_free
#print axioms ModuleObjects.Density.restriction_bijective
#print axioms ModuleObjects.Density.whiskerLeft_mul
#print axioms ModuleObjects.Density.mul_whiskerRight
#print axioms ModuleObjects.Density.pre_equivalence
#print axioms ModuleObjects.Density.pre_iso_target
#print axioms ModuleObjects.Density.pre_prod
#print axioms ModuleObjects.Density.pre_step
#print axioms ModuleObjects.Density.fixHead
#print axioms ModuleObjects.Density.fixTail
#print axioms ModuleObjects.Density.pre_total
#print axioms ModuleObjects.Density.change
#print axioms ModuleObjects.Density.change_tmul
#print axioms ModuleObjects.Density.entry_tmul
#print axioms ModuleObjects.Density.freeBase
#print axioms ModuleObjects.Density.freeBase_tmul
#print axioms ModuleObjects.Density.cochainEquiv
#print axioms ModuleObjects.Density.cochainEquiv_free
#print axioms ModuleObjects.Density.cochainEquiv_gen
