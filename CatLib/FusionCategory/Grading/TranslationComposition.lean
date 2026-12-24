/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:50:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentTranslations
public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.Precomposition

/-!
# Reassociating homogeneous translations

The unit and associativity isomorphisms, and the compatibility with
evaluation of a right module functor, are isomorphisms of module functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits MonoidalOpposite
open scoped Classical MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
    {g h l : G}
local notation "D" => γ.Component 1
local notation "Q" g:max => γ.component k C g
local notation "M" g:max => γ.Component g
local notation "H" g:max l:max => ModuleFunctor (γ.Component 1)ᴹᵒᵖ (γ.Component g) (γ.Component l)
local notation "B" g:max l:max => BimoduleFunctor (γ.Component 1) (γ.Component 1)
    (γ.Component g) (γ.Component l)
open MonoidalLeftAction

def translationIsoMk {F J : H g l} (e : F.toFunctor ≅ J.toFunctor)
    (q : IsModuleNatTrans (D)ᴹᵒᵖ e.hom) : F ≅ J :=
  ModuleFunctor.isoMk e q (q.inv e)

/-- A tensor factor of degree one equal to the unit acts trivially. -/
def translationUnit (g : G) :
    (γ.componentTranslations (one_mul g)).obj (𝟙_ D) ≅ ModuleFunctor.id (D)ᴹᵒᵖ (M g) := by
  refine translationIsoMk γ (NatIso.ofComponents (fun X => (Q g).isoMk (λ_ X.obj))
    (fun f => (Q g).hom_ext (leftUnitor_naturality f.hom))) ?_
  intro A X
  apply (Q g).hom_ext
  change (α_ (𝟙_ C) X.obj A.unmop.obj).hom ≫ (λ_ _).hom =
    (λ_ X.obj).hom ▷ A.unmop.obj ≫ 𝟙 _
  monoidal

/-- Tensoring by a product agrees with successive left translations. -/
def translationAssoc {a b c ab bc t : G} (p : a*b = ab) (q : b*c = bc)
    (r : ab*c = t) (s : a*bc = t) (X : M a) (Y : M b) :
    (γ.componentTranslations r).obj ⟨X.obj ⊗ Y.obj,p ▸ γ.tensor_support X.property Y.property⟩ ≅
      ((γ.componentTranslations q).obj Y).comp ((γ.componentTranslations s).obj X) := by
  refine translationIsoMk γ (NatIso.ofComponents (fun Z => (Q t).isoMk (α_ X.obj Y.obj Z.obj))
    (fun f => (Q t).hom_ext (associator_naturality_right _ _ f.hom))) ?_
  intro A Z
  exact (Q t).hom_ext (pentagon X.obj Y.obj Z.obj A.unmop.obj).symm

/-- The lineator is a comparison of right module functors on the regular module. -/
def translationEvaluation (F : H g l) (X : M g) :
    (γ.componentTranslations (mul_one l)).obj (F.toFunctor.obj X) ≅
      ((γ.componentTranslations (mul_one g)).obj X).comp F := by
  refine translationIsoMk γ (NatIso.ofComponents
    (fun A => asIso (μₗ F.toFunctor (mop A) X))
    (fun f => μₗ_naturality_left F.toFunctor (f.mop) X)) ?_
  intro A Y
  let B' := mop Y
  apply (cancel_mono (F.toFunctor.map (αₗ A B' X).hom)).mp
  change ((αₗ A B' (F.toFunctor.obj X)).inv ≫ μₗ F.toFunctor (A ⊗ B') X) ≫ _ = _
  rw [Category.assoc, μₗ_associativity, Iso.inv_hom_id_assoc]
  change _ = (A ⊴ₗ μₗ F.toFunctor B' X ≫ μₗ F.toFunctor A (B' ⊙ₗ X) ≫
    F.toFunctor.map (αₗ A B' X).inv) ≫ F.toFunctor.map (αₗ A B' X).hom
  simp

end CatLib.FusionGrading
