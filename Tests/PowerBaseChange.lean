/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:45:19 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Base change in every degree under the assumptions of Proposition 3 on the categories -/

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

example : Cosimplicial.Tangent.AlgebraIso (Cosimplicial.Tangent.tensor K (powerAlgebra F k))
    (powerAlgebra (ModuleObjects.lift k K F) k) := powerBase k K F

example (n : ℕ) : K ⊗[k] End (power F n) ≃ₐ[k] End (power (ModuleObjects.lift k K F) n) :=
  powerEquiv k K F n

example (a : K) (s : End (power F 2)) (X : Fin 2 → ModuleObjects k K C) :
    q ((ModuleObjects.lift k K F).obj (X 0)) ((ModuleObjects.lift k K F).obj (X 1)) ≫
      ModuleObjects.hom ((powerEquiv k K F 2 (a ⊗ₜ[k] s)).asHom.app X) =
    s.asHom.app (ground X) ≫
      q ((ModuleObjects.lift k K F).obj (X 0)) ((ModuleObjects.lift k K F).obj (X 1)) ≫
        (((power (ModuleObjects.lift k K F) 2).obj X).ρ a).asHom := by
  have e := powerEquiv_app k K F a s X
  rw [powerProjection_two] at e
  exact e

#print axioms TensorNerve.Diagram.map_extend
#print axioms TensorNerve.Diagram.square
#print axioms Cosimplicial.Tangent.tensor
#print axioms Cosimplicial.Tangent.AlgebraIso.tensor
#print axioms ModuleObjects.Density.extend_mul
#print axioms ModuleObjects.Density.extend_free
#print axioms ModuleObjects.Density.cochainEquiv_act
#print axioms ModuleObjects.Density.cochainEquiv_natural
#print axioms ModuleObjects.Density.diagramBase
#print axioms ModuleObjects.Density.powerBase
#print axioms ModuleObjects.Density.powerEquiv
#print axioms ModuleObjects.Density.powerEquiv_natural
#print axioms TensorNerve.mapCons
#print axioms TensorNerve.mapCons_inv
#print axioms ModuleObjects.Density.presentWord
#print axioms ModuleObjects.Density.quotient
#print axioms ModuleObjects.Density.quotient_succ
#print axioms ModuleObjects.Density.quotient_epi
#print axioms ModuleObjects.Density.evaluate_word
#print axioms ModuleObjects.Density.powerProjection
#print axioms ModuleObjects.Density.powerProjection_epi
#print axioms ModuleObjects.Density.powerEquiv_app
#print axioms ModuleObjects.Density.foldProjection
#print axioms ModuleObjects.Density.fold_commutes
#print axioms ModuleObjects.Density.powerProjection_zero
#print axioms ModuleObjects.Density.powerProjection_succ
#print axioms ModuleObjects.Density.powerProjection_one
#print axioms ModuleObjects.Density.powerProjection_two
