/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:56:09 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Endomorphisms on module objects over a finite projective algebra -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open ModuleObjects
open scoped TensorProduct DualNumber CatLib.ModuleObjects.Dual
variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] [HasFiniteBiproducts C]
  [HasCokernels C] (F : C ⥤ D) [F.Additive] [F.Linear k]

example (K : Type*) [Ring K] [Algebra k K] [Module.Finite k K] [Module.Projective k K] :
    ModuleObjects.centralizer k K (End F) ≃ₐ[k] End (ModuleObjects.lift k K F) :=
  centralizerEquiv k K F

example (K : Type*) [CommRing K] [Algebra k K] [Module.Finite k K] [Module.Projective k K] :
    K ⊗[k] End F ≃ₐ[k] End (ModuleObjects.lift k K F) := projectiveEquiv k K F

example (x : (End F)[ε]) (M : ModuleObjects k k[ε] C) :
    ModuleObjects.hom ((infinitesimalEquiv k F x).asHom.app M) =
      x.fst.asHom.app M.obj + x.snd.asHom.app M.obj ≫ F.map (M.ρ ε).asHom :=
  infinitesimalEquiv_app k F x M

#print axioms ModuleObjects.extend
#print axioms ModuleObjects.scalar_commute
#print axioms ModuleObjects.baseChange
#print axioms ModuleObjects.baseChange_app
#print axioms ModuleObjects.scalarChange_app
#print axioms ModuleObjects.representation
#print axioms ModuleObjects.restrict_injective
#print axioms ModuleObjects.DualFamily.entry_app
#print axioms ModuleObjects.DualFamily.entry_ext
#print axioms ModuleObjects.DualFamily.recover
#print axioms ModuleObjects.DualFamily.recover_tmul
#print axioms ModuleObjects.DualFamily.reconstruct
#print axioms ModuleObjects.DualFamily.underlyingEquiv
#print axioms ModuleObjects.equivariantEquiv
#print axioms ModuleObjects.centralizer
#print axioms ModuleObjects.fromCenter
#print axioms ModuleObjects.rawEquiv_mem
#print axioms ModuleObjects.centralizerEquiv
#print axioms ModuleObjects.centralizerEquiv_apply
#print axioms ModuleObjects.centralizer_criterion
#print axioms ModuleObjects.exact_test
#print axioms ModuleObjects.test_tensor
#print axioms ModuleObjects.fromCenter_bijective
#print axioms ModuleObjects.flatEquiv
#print axioms ModuleObjects.flatEquiv_apply
#print axioms ModuleObjects.projectiveEquiv
#print axioms ModuleObjects.projectiveEquiv_apply
#print axioms ModuleObjects.commutative_baseChange
#print axioms ModuleObjects.Dual.tensorEquiv
#print axioms ModuleObjects.infinitesimalEquiv
#print axioms ModuleObjects.infinitesimalEquiv_app
