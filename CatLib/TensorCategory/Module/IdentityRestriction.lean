/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:32:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.IdentityLineator

/-! # Tensor comparison for module endofunctors under a change of action -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [s : MonoidalLeftAction C M]

/-- A second action on the same category, identified with the first via the identity. -/
structure Comparison (s : MonoidalLeftAction C M) where
  other : MonoidalLeftAction C M
  linear : @Functor.LeftLinear M M _ _ (𝟭 M) C _ _ s other

variable [RightRigidCategory C] (d : Comparison s)
local notation "Src" => @ModuleFunctor C _ _ M M _ _ d.other d.other
local notation "I" => iso s d.other d.linear
local notation "T" => change s d.other d.linear

def map : (Src) ⥤ ModuleFunctor C M M where
  obj := T
  map {F G} f := by
    refine ⟨(letI := d.other; f.hom),?_⟩
    let := d.other
    let u := f.hom
    intro X m
    rw [change_map,change_map]
    have h := f.comm X m
    have n := f.hom.naturality (I X m).hom
    have r := @δₗ_naturality_right M M _ _ _ C _ _ s d.other
      (@Functor.LeftLinear.toOplaxLeftLinear M M _ _ _ C _ _ s d.other d.linear) X _ _ (u.app m)
    change (letI := s; X ⊴ₗ u.app m) ≫ (I X (G.toFunctor.obj m)).inv =
      (I X (F.toFunctor.obj m)).inv ≫ _ at r
    erw [Category.assoc,Category.assoc,n,← Category.assoc _ (f.hom.app _),h,
      ← Category.assoc (letI := s; X ⊴ₗ u.app m),r,Category.assoc,Category.assoc]
    rfl

def unitIso : ModuleFunctor.id C M ≅ (T) (letI := d.other; ModuleFunctor.id C M) := by
  refine ModuleFunctor.isoMk (Iso.refl (𝟭 M)) ?_ ?_ <;>
    intro X m <;> rw [change_map] <;>
    change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 m ≫ _ <;>
    simp only [actionHomRight_id,Category.id_comp,Category.comp_id] <;>
    first
    | exact (show 𝟙 _ = (I X m).inv ≫ 𝟙 _ ≫ (I X m).hom by simp)
    | exact (show (I X m).inv ≫ 𝟙 _ ≫ (I X m).hom = 𝟙 _ by simp)

def tensorIso (F G : Src) :
    (T F).comp (T G) ≅ T (letI := d.other; F.comp G) := by
  refine ModuleFunctor.isoMk (Iso.refl (letI := d.other; F.toFunctor ⋙ G.toFunctor)) ?_ ?_ <;>
    intro X m <;> change _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ _ <;>
    rw [Category.comp_id,actionHomRight_id,Category.id_comp] <;>
    rw [ModuleFunctor.comp_lineator (T F),change_map,change_map,change_map] <;>
    simp only [ModuleFunctor.comp_lineator] <;>
    simp only [ModuleFunctor.comp,change,backward,forward,
      Functor.comp_map,Functor.comp_obj,Functor.id_map,Functor.id_obj,
      CategoryTheory.Functor.map_comp,Category.assoc,
      Iso.hom_inv_id_map_assoc]

variable (k : Type*) [Field k] [Abelian M] [Linear k M]

/-- On the underlying endofunctors and transformations this is the identity. -/
def mapExact :
    (letI := d.other; RightExactModuleFunctor C M M k) ⥤ RightExactModuleFunctor C M M k :=
  (rightExactModuleFunctor C M M k).lift
    ((letI := d.other; (rightExactModuleFunctor C M M k).ι) ⋙ map d) fun F => F.property

instance mapExact_monoidal : (mapExact d k).Monoidal := by
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := ObjectProperty.isoMk _ (unitIso d)
    μIso F G := ObjectProperty.isoMk _ (tensorIso d F.obj G.obj)
    μIso_hom_natural_left := by
      intro F G f H
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let := d.other
      change H.obj.toFunctor.map (f.hom.hom.app m) ≫ 𝟙 _ = 𝟙 _ ≫ H.obj.toFunctor.map (f.hom.hom.app m)
      simp
    μIso_hom_natural_right := by
      intro F G H f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let := d.other
      change f.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app _
      simp
    associativity := by
      intro F G H
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let := d.other
      change H.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := by
      intro F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let := d.other
      change 𝟙 _ = F.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp
    right_unitality := by
      intro F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      let := d.other
      change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp }

end CatLib.IdentityLineator
