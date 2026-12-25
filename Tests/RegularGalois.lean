/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:42:22 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # The Galois criterion and inverse formula -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [HopfAlgebra k H]
open ModuleObjects.Diagonal.Bar.Galois
open scoped TensorProduct

example (d : H →ₗ[k] H ⊗[k] H) (h : Equivariant d) :
    Function.Bijective (canonical d) ↔ IsUnit (d 1) := galois_iff h

example (c : RegularGalois k H) : (recover c).val.inv = c.val.comul 1 := recover_inv c

#print axioms ModuleObjects.Diagonal.Bar.Galois.Equivariant
#print axioms ModuleObjects.Diagonal.Bar.Galois.right
#print axioms ModuleObjects.Diagonal.Bar.Galois.right_equivariant
#print axioms ModuleObjects.Diagonal.Bar.Galois.eq_right
#print axioms ModuleObjects.Diagonal.Bar.Galois.coassoc_inv
#print axioms ModuleObjects.Diagonal.Bar.Galois.augmentation
#print axioms ModuleObjects.Diagonal.Bar.Galois.normalized_augmentation
#print axioms ModuleObjects.Diagonal.Bar.Galois.coalgebra
#print axioms ModuleObjects.Diagonal.Bar.Galois.canonical
#print axioms ModuleObjects.Diagonal.Bar.Galois.canonical_tmul
#print axioms ModuleObjects.Diagonal.Bar.Galois.canonical_eq
#print axioms ModuleObjects.Diagonal.Bar.Galois.twist_bijective
#print axioms ModuleObjects.Diagonal.Bar.Galois.bijective_iff
#print axioms ModuleObjects.Diagonal.Bar.Galois.translation
#print axioms ModuleObjects.Diagonal.Bar.Galois.translation_cancel
#print axioms ModuleObjects.Diagonal.Bar.Galois.standardEquiv
#print axioms ModuleObjects.Diagonal.Bar.Galois.standard_bijective
#print axioms ModuleObjects.Diagonal.Bar.Galois.galois
#print axioms ModuleObjects.Diagonal.Bar.Galois.galois_iff
#print axioms ModuleObjects.Diagonal.Bar.Galois.counit_unique
#print axioms ModuleObjects.Diagonal.Bar.Galois.coalgebra_ext
#print axioms ModuleObjects.Diagonal.Bar.Galois.ofSolution_comul
#print axioms ModuleObjects.Diagonal.Bar.Galois.ofSolution_counit
#print axioms ModuleObjects.Diagonal.Bar.Galois.recover_inv
#print axioms ModuleObjects.Diagonal.Bar.Galois.regularEquiv
