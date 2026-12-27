/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:27:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteBimoduleCategory
public import CatLib.FusionCategory.Morita.RightTranslations
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-! # Left translations as right module endofunctors

Interchanging the left and right actions reverses both tensor orders
and inverts the interchange. Applying right translation to the resulting
bimodule gives the tensor functor needed for the outer left action on a
relative Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

namespace BimoduleCategory
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] (b : BimoduleCategory C D M)

local notation "R" => MonoidalRightAction.actionRight M

theorem interchange_assoc_hom (X : C) (m : M) (Y Z : D) :
    μₗ (R (Y ⊗ Z)) X m ≫ (αᵣ (X ⊙ₗ m) Y Z).hom =
      X ⊴ₗ (αᵣ m Y Z).hom ≫ μₗ (R Z) X (m ⊙ᵣ Y) ≫ μₗ (R Y) X m ⊵ᵣ Z := by
  apply (cancel_mono (αᵣ (X ⊙ₗ m) Y Z).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, b.tensor,
    MonoidalLeftAction.actionHomRight_hom_inv_assoc]

theorem interchange_assoc_inv (X : C) (m : M) (Y Z : D) :
    δₗ (R (Y ⊗ Z)) X m ≫ X ⊴ₗ (αᵣ m Y Z).hom =
      (αᵣ (X ⊙ₗ m) Y Z).hom ≫ δₗ (R Y) X m ⊵ᵣ Z ≫ δₗ (R Z) X (m ⊙ᵣ Y) := by
  apply (cancel_epi (μₗ (R (Y ⊗ Z)) X m)).mp
  rw [μₗ_comp_δₗ_assoc, ← Category.assoc, b.interchange_assoc_hom]
  simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    μₗ_comp_δₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  exact (Category.comp_id _).symm

/-- A left translation preserves the right action via the inverse
interchange isomorphism. -/
@[instance_reducible] def flipTranslation (X : C) :
    (MonoidalLeftAction.actionLeft M X).LeftLinear Dᴹᵒᵖ where
  μₗ Y m := δₗ (R Y.unmop) X m
  δₗ Y m := μₗ (R Y.unmop) X m
  μₗ_comp_δₗ Y m := δₗ_comp_μₗ (R Y.unmop) X m
  δₗ_comp_μₗ Y m := μₗ_comp_δₗ (R Y.unmop) X m
  μₗ_naturality_left {Y Z} g m := by
    change (X ⊙ₗ m) ⊴ᵣ g.unmop ≫ δₗ (R Z.unmop) X m =
      δₗ (R Y.unmop) X m ≫ X ⊴ₗ (m ⊴ᵣ g.unmop)
    apply (cancel_epi (μₗ (R Y.unmop) X m)).mp
    have e : μₗ (R Y.unmop) X m ≫ (X ⊙ₗ m) ⊴ᵣ g.unmop =
        X ⊴ₗ (m ⊴ᵣ g.unmop) ≫ μₗ (R Z.unmop) X m := b.naturality g.unmop X m
    erw [← Category.assoc, e, Category.assoc, μₗ_comp_δₗ, Category.comp_id, μₗ_comp_δₗ_assoc]
  δₗ_naturality_left g m := (b.naturality g.unmop X m).symm
  μₗ_naturality_right Y {_ _} f := δₗ_naturality_right (R Y.unmop) X f
  δₗ_naturality_right Y {_ _} f := μₗ_naturality_right (R Y.unmop) X f
  μₗ_associativity Y Z m := b.interchange_assoc_inv X m Z.unmop Y.unmop
  δₗ_associativity Y Z m := b.interchange_assoc_hom X m Z.unmop Y.unmop
  μₗ_unitality m := by
    change (ρᵣ[D] (X ⊙ₗ m)).hom = δₗ (R (𝟙_ D)) X m ≫ X ⊴ₗ (ρᵣ[D] m).hom
    rw [← b.unit, δₗ_comp_μₗ_assoc]
  δₗ_unitality_inv m := by
    change (ρᵣ[D] (X ⊙ₗ m)).inv = X ⊴ₗ (ρᵣ[D] m).inv ≫ μₗ (R (𝟙_ D)) X m
    apply (cancel_mono (ρᵣ[D] (X ⊙ₗ m)).hom).mp
    rw [Category.assoc, b.unit, Iso.inv_hom_id, ← MonoidalLeftAction.actionHomRight_comp,
      Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id]

/-- Turn a `(C,D)`-bimodule into a `(Dᴹᵒᵖ,Cᴹᵒᵖ)`-bimodule. -/
@[instance_reducible] def flip : BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M where
  translation X := b.flipTranslation X.unmop
  naturality f Y m := (δₗ_naturality_left (R Y.unmop) f.unmop m).symm
  tensor Y m X Z := δₗ_associativity_inv (R Y.unmop) Z.unmop X.unmop m
  unit Y m := δₗ_unitality_hom (R Y.unmop) m

end BimoduleCategory

namespace FiniteBimoduleCategory
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] (M : FiniteBimoduleCategory k C D)

/-- Left translation by `X` commutes with the right action and preserves
finite colimits. Composition of translations reverses the tensor order. -/
def exactLeftTranslations : Cᴹᵒᵖ ⥤ RightExactModuleFunctor Dᴹᵒᵖ M.carrier M.carrier k :=
  (rightExactModuleFunctor Dᴹᵒᵖ M.carrier M.carrier k).lift M.bimodule.flip.rightTranslations
    (fun X => M.leftBy X.unmop)

instance : M.exactLeftTranslations.Monoidal :=
  monoidalLift (rightExactModuleFunctor Dᴹᵒᵖ M.carrier M.carrier k)
    M.bimodule.flip.rightTranslations (fun X => M.leftBy X.unmop)

end FiniteBimoduleCategory
end CatLib
