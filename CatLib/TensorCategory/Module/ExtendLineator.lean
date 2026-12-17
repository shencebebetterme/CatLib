/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:04:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction

/-! # Extending a lineator across a monoidal equivalence

Fullness lets us test naturality at all maps between images. Essential
surjectivity then extends the lineator by conjugation, independently
of the chosen representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] {M N : Type*} [Category* M] [Category* N]
    [MonoidalLeftAction B M] [MonoidalLeftAction B N]

variable [e.IsEquivalence]
    (F : letI := action e M; letI := action e N; ModuleFunctor A M N)

/-- Underlying functor between the two restricted actions. -/
abbrev underlying : M ⥤ N := by
  letI := action e M
  letI := action e N
  exact F.toFunctor

local notation "L" => underlying e F

/-- Use a chosen representative for the acting object. -/
def extendMap (Y : B) (m : M) : Y ⊙ₗ (L).obj m ⟶ (L).obj (Y ⊙ₗ m) := by
  letI := action e M
  letI := action e N
  let i := e.objObjPreimageIso Y
  exact i.inv ⊵ₗ (L).obj m ≫ μₗ F.toFunctor (e.objPreimage Y) m ≫ (L).map (i.hom ⊵ₗ m)

instance extendMap_isIso (Y : B) (m : M) : IsIso (extendMap e F Y m) := by
  let := action e M
  let := action e N
  unfold extendMap
  infer_instance

/-- Naturality along a map out of an object in the image of e. -/
@[reassoc] theorem from_image (X : A) {Y : B} (f : e.obj X ⟶ Y) (m : M) :
    letI := action e M
    letI := action e N
    f ⊵ₗ (L).obj m ≫ extendMap e F Y m = μₗ F.toFunctor X m ≫ (L).map (f ⊵ₗ m) := by
  let := action e M
  let := action e N
  let i := e.objObjPreimageIso Y
  obtain ⟨a, ha⟩ := e.map_surjective (f ≫ i.inv)
  have nat : e.map a ⊵ₗ (L).obj m ≫ μₗ F.toFunctor (e.objPreimage Y) m =
      μₗ F.toFunctor X m ≫ (L).map (e.map a ⊵ₗ m) := μₗ_naturality_left F.toFunctor a m
  unfold extendMap
  rw [← comp_actionHomLeft_assoc, ← ha, ← Category.assoc, nat, Category.assoc, ← (L).map_comp,
    ← comp_actionHomLeft, ha, Category.assoc, i.inv_hom_id, Category.comp_id]

theorem extendMap_obj (X : A) (m : M) :
    letI := action e M
    letI := action e N
    extendMap e F (e.obj X) m = μₗ F.toFunctor X m := by
  let := action e M
  let := action e N
  have h := from_image e F X (𝟙 _) m
  rw [id_actionHomLeft, Category.id_comp, id_actionHomLeft] at h
  erw [(L).map_id, Category.comp_id] at h
  exact h

@[reassoc] theorem extendMap_naturality_left {X Y : B} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ (L).obj m ≫ extendMap e F Y m =
      extendMap e F X m ≫ (L).map (f ⊵ₗ m) := by
  let i := e.objObjPreimageIso X
  apply (cancel_epi (i.hom ⊵ₗ (L).obj m)).mp
  rw [← comp_actionHomLeft_assoc, from_image, ← Category.assoc, from_image, Category.assoc,
    ← (L).map_comp, ← comp_actionHomLeft]

@[reassoc] theorem extendMap_naturality_right (X : B) {m n : M} (g : m ⟶ n) :
    X ⊴ₗ (L).map g ≫ extendMap e F X n =
      extendMap e F X m ≫ (L).map (X ⊴ₗ g) := by
  let := action e M
  let := action e N
  let i := e.objObjPreimageIso X
  have h : e.obj (e.objPreimage X) ⊴ₗ (L).map g ≫ μₗ F.toFunctor (e.objPreimage X) n =
      μₗ F.toFunctor (e.objPreimage X) m ≫ (L).map (e.obj (e.objPreimage X) ⊴ₗ g) :=
    μₗ_naturality_right F.toFunctor (e.objPreimage X) g
  apply (cancel_epi (i.hom ⊵ₗ (L).obj m)).mp
  rw [← action_exchange_assoc, from_image, ← Category.assoc, h, Category.assoc,
    from_image_assoc, ← (L).map_comp, ← (L).map_comp, action_exchange]

theorem extendMap_unit (m : M) : (λₗ[B] ((L).obj m)).hom =
    extendMap e F (𝟙_ B) m ≫ (L).map (λₗ[B] m).hom := by
  let := action e M
  let := action e N
  apply (cancel_epi (η e ⊵ₗ (L).obj m)).mp
  rw [← Category.assoc _ (extendMap ..), from_image, Category.assoc, ← (L).map_comp]
  exact μₗ_unitality (C := A) F.toFunctor m

omit [e.IsEquivalence] in
private theorem tensor_naturality {U V : A} {X Y : B} (i : e.obj U ≅ X) (j : e.obj V ≅ Y)
    (p : M) :
      (δ e U V ≫ (i.hom ⊗ₘ j.hom)) ⊵ₗ p ≫ (αₗ X Y p).hom =
        (δ e U V ⊵ₗ p ≫ (αₗ (e.obj U) (e.obj V) p).hom) ≫
          e.obj U ⊴ₗ j.hom ⊵ₗ p ≫ i.hom ⊵ₗ (Y ⊙ₗ p) := by
    rw [comp_actionHomLeft_assoc, Category.assoc]
    congr 1
    simpa only [actionHom_def', actionHomRight_id, Category.id_comp] using
      actionAssocIso_hom_naturality i.hom j.hom (𝟙 p)

/-- Associativity can be tested on the chosen representatives of both inputs.
The tensor comparison of e transports their product. -/
theorem extendMap_assoc (X Y : B) (m : M) :
    extendMap e F (X ⊗ Y) m ≫ (L).map (αₗ X Y m).hom =
      (αₗ X Y ((L).obj m)).hom ≫ X ⊴ₗ extendMap e F Y m ≫ extendMap e F X (Y ⊙ₗ m) := by
  let := action e M
  let := action e N
  let U := e.objPreimage X
  let V := e.objPreimage Y
  let i := e.objObjPreimageIso X
  let j := e.objObjPreimageIso Y
  let f := δ e U V ≫ (i.hom ⊗ₘ j.hom)
  have h : μₗ F.toFunctor (U ⊗ V) m ≫
      (L).map (δ e U V ⊵ₗ m ≫ (αₗ (e.obj U) (e.obj V) m).hom) =
      (δ e U V ⊵ₗ (L).obj m ≫ (αₗ (e.obj U) (e.obj V) ((L).obj m)).hom) ≫
        e.obj U ⊴ₗ μₗ F.toFunctor V m ≫ μₗ F.toFunctor U (e.obj V ⊙ₗ m) :=
    μₗ_associativity F.toFunctor U V m
  have w : e.obj U ⊴ₗ (L).map (j.hom ⊵ₗ m) ≫ μₗ F.toFunctor U (Y ⊙ₗ m) =
      μₗ F.toFunctor U (e.obj V ⊙ₗ m) ≫ (L).map (e.obj U ⊴ₗ j.hom ⊵ₗ m) :=
    μₗ_naturality_right F.toFunctor U (j.hom ⊵ₗ m)
  apply (cancel_epi (f ⊵ₗ (L).obj m)).mp
  rw [← Category.assoc, from_image, Category.assoc, ← (L).map_comp,
    tensor_naturality e i j m, (L).map_comp,
    ← Category.assoc, h, ← Category.assoc (f ⊵ₗ _), tensor_naturality e i j _]
  simp only [Category.assoc]
  rw [← action_exchange_assoc, from_image, ← actionHomRight_comp_assoc, from_image,
    actionHomRight_comp_assoc, reassoc_of% w, (L).map_comp]

/-- Recover a B-module functor, with no change of the underlying functor. -/
def extend : ModuleFunctor B M N := by
  letI : (L).LaxLeftLinear B := {
    μₗ := extendMap e F
    μₗ_naturality_left := fun g m => extendMap_naturality_left e F g m
    μₗ_naturality_right := fun X {_ _} g => extendMap_naturality_right e F X g
    μₗ_associativity := extendMap_assoc e F
    μₗ_unitality := extendMap_unit e F }
  letI (X : B) (m : M) : IsIso (μₗ L X m) := extendMap_isIso e F X m
  exact { toFunctor := L, linear := ModuleInternalHom.leftLinearOfIsIso L }

end CatLib.RestrictAction
