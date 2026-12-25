/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:33:38 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Relative Künneth formula for two algebras over a field -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open scoped CatLib.FiniteVectorSpaces TensorProduct
open LeftActionModules.Braided
universe u w

example (k : Type u) [Field k] (A B : FGModuleCat.{u} k) [MonObj A] [MonObj B]
    (L K : LeftActionModules (FGModuleCat.{u} k) A)
    (W W' : LeftActionModules (FGModuleCat.{u} k) B)
    (i : ℕ) [HasExt.{w} (LeftActionModules (FGModuleCat.{u} k) A)] :
    CatLib.Bar.relativeExt (adjunction A B) ((product A B).obj (L,W)) k
      ((product A B).obj (K,W')) i ≃ₗ[k] Abelian.Ext.{w} L K i ⊗[k] (W ⟶ W') :=
  algebraExt k A B L K W W' i

#print axioms ModuleInternalHom.orbitEquiv_tensor
#print axioms LeftActionModules.exteriorEquiv
#print axioms LeftActionModules.exterior_projective
#print axioms LeftActionModules.exterior_allowable
#print axioms LeftActionModules.exterior_resolves
#print axioms LeftActionModules.exteriorComplexIso
#print axioms LeftActionModules.exteriorExtEquiv
#print axioms LeftActionModules.Braided.action
#print axioms LeftActionModules.Braided.product_action
#print axioms LeftActionModules.Braided.balanced
#print axioms LeftActionModules.Braided.monadIso
#print axioms LeftActionModules.Braided.equivalence
#print axioms LeftActionModules.Braided.adjunction
#print axioms LeftActionModules.Braided.product_projective
#print axioms LeftActionModules.Braided.homEquiv_apply
#print axioms LeftActionModules.Braided.homEquiv_symm
#print axioms LeftActionModules.Braided.productExt
#print axioms LeftActionModules.Braided.productOrdinary
#print axioms LeftActionModules.Braided.internalHom_exists
#print axioms LeftActionModules.Braided.productExtFinite
#print axioms LeftActionModules.Braided.unitInternalHom
#print axioms LeftActionModules.Braided.augmentedExt
#print axioms LinearEvaluation.units
#print axioms LeftActionModules.Braided.tensorFormula
#print axioms LeftActionModules.Braided.algebraExt
