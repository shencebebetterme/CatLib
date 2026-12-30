/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:09:58 +08:00
-/
module

public import CatLib.CategoryTheory.ChosenPreimages
public import CatLib.TensorCategory.Module.OrbitProduct
public import CatLib.TensorCategory.Module.RestrictTransformations
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Pi.Basic

/-! # The category of module equivalences over a fixed orbit bijection

Morphisms here are arbitrary equivariant natural transformations, including
noninvertible ones. Restricting to the components is fully faithful for any
orbit set. For a finite orbit set this gives an equivalence of categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

/-- Module equivalences with all module natural transformations between them. -/
abbrev AsCategory (C M N : Type*) [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N] :=
  InducedCategory (ModuleFunctor C M N) (fun E : ModuleEquivalence C M N => E.toModuleFunctor)

variable (k : Type*) [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] [Linear k M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [MonoidalLeftAction C N] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (e : ActionOrbit k hM ≃ ActionOrbit k hN)

local notation "P" => (actionComponent k hM)
local notation "Q" => (fun i => actionComponent k hN (e i))
local notation "p" => (actionComponent.stable k hM)
local notation "q" => (fun i => actionComponent.stable k hN (e i))

/-- The induced category of equivalences with the given effect on orbits. -/
abbrev OverOrbit :=
  InducedCategory (ModuleFunctor C M N)
    (fun E : {E : ModuleEquivalence C M N // E.orbitEquiv k hM hN = e} => E.val.toModuleFunctor)

/-- The equivalence on transformation spaces is actual restriction. -/
def componentHomEquiv (E F : ModuleEquivalence C M N)
    (u : E.orbitEquiv k hM hN = e) (v : F.orbitEquiv k hM hN = e) :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    (E.toModuleFunctor ⟶ F.toModuleFunctor) ≃
      (∀ i, (E.restrictComponents k hM hN e u i).toModuleFunctor ⟶
        (F.restrictComponents k hM hN e v i).toModuleFunctor) := by
  letI := fun i => fullSubcategoryAction _ (p i)
  letI := fun i => fullSubcategoryAction _ (q i)
  letI : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  letI : F.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  have maps (A : ModuleEquivalence C M N) (w : A.orbitEquiv k hM hN = e)
      (i) (x : (P i).FullSubcategory) : Q i (A.toFunctor.obj x.obj) := by
    rw [← w]
    exact (A.actionComponent_iff k hM hN i x.obj).mpr x.property
  exact (actionComponent.directSum k hM).restrictHomEquiv q E.toModuleFunctor F.toModuleFunctor
    (maps E u) (maps F v)

/-- Restriction to the matched components, with componentwise action on transformations. -/
def restrictionFunctor :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    OverOrbit k hM hN e ⥤
      (∀ i, AsCategory C (P i).FullSubcategory (Q i).FullSubcategory) := by
  letI := fun i => fullSubcategoryAction _ (p i)
  letI := fun i => fullSubcategoryAction _ (q i)
  exact {
    obj E := E.val.restrictComponents k hM hN e E.property
    map {E F} a := fun i => InducedCategory.homMk
      (componentHomEquiv k hM hN e E.val F.val E.property F.property a.hom i)
    map_id E := funext fun i => InducedCategory.hom_ext
      (ModuleFunctor.Hom.ext (NatTrans.ext (funext fun x => ObjectProperty.hom_ext _ rfl)))
    map_comp a b := funext fun i => InducedCategory.hom_ext
      (ModuleFunctor.Hom.ext (NatTrans.ext (funext fun x => ObjectProperty.hom_ext _ rfl))) }

/-- Equivariant transformations glue along all orbits without a cardinality bound. -/
def restrictionFullyFaithful :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    (restrictionFunctor k hM hN e).FullyFaithful := by
  letI := fun i => fullSubcategoryAction _ (p i)
  letI := fun i => fullSubcategoryAction _ (q i)
  let W := restrictionFunctor k hM hN e
  let a (E F : OverOrbit k hM hN e) : (E ⟶ F) ≃ (W.obj E ⟶ W.obj F) :=
    InducedCategory.homEquiv.trans <|
      (componentHomEquiv k hM hN e E.val F.val E.property F.property).trans
        (Equiv.piCongrRight fun i => (InducedCategory.homEquiv (X := W.obj E i) (Y := W.obj F i)).symm)
  exact {
    preimage := fun {E F} f => (a E F).symm f
    map_preimage := fun {E F} f => (a E F).apply_symm_apply f
    preimage_map := fun {E F} f => (a E F).symm_apply_apply f }

/-- The product of the categories of equivalences on matched components
recovers the category of equivalences with this orbit map. The inverse
is the explicit gluing construction, including for the empty product. -/
def restrictionEquivalence [Finite (ActionOrbit k hM)] :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    OverOrbit k hM hN e ≌
      (∀ i, AsCategory C (P i).FullSubcategory (Q i).FullSubcategory) := by
  letI := fun i => fullSubcategoryAction _ (p i)
  letI := fun i => fullSubcategoryAction _ (q i)
  exact equivalenceOfLifts (restrictionFunctor k hM hN e) (restrictionFullyFaithful k hM hN e)
    (fun A => ⟨glueComponents k hM hN e A, orbitEquiv_glueComponents k hM hN e A⟩)
    (fun A => Pi.isoMk fun i => InducedCategory.isoMk (restrict_glueIso k hM hN e A i))

@[simp] theorem restrictionEquivalence_inverse_obj [Finite (ActionOrbit k hM)]
    (A : ComponentFamily k hM hN e) :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    ((restrictionEquivalence k hM hN e).inverse.obj A).val = glueComponents k hM hN e A := rfl

/-- The counit restricts on each orbit to the chosen comparison of the glued
functor with that component. -/
theorem restrictionEquivalence_counit [Finite (ActionOrbit k hM)]
    (A : ComponentFamily k hM hN e) (i : ActionOrbit k hM) :
    letI := fun j => fullSubcategoryAction _ (p j)
    letI := fun j => fullSubcategoryAction _ (q j)
    ((restrictionEquivalence k hM hN e).counitIso.hom.app A i).hom =
      (restrict_glueIso k hM hN e A i).hom := rfl

instance restriction_isEquivalence [Finite (ActionOrbit k hM)] :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    (restrictionFunctor k hM hN e).IsEquivalence := by
  let := fun i => fullSubcategoryAction _ (p i)
  let := fun i => fullSubcategoryAction _ (q i)
  exact (restrictionEquivalence k hM hN e).isEquivalence_functor

variable (E F : ModuleEquivalence C M N)
    (u : E.orbitEquiv k hM hN = e) (v : F.orbitEquiv k hM hN = e)

/-- The isomorphism between any pair of restrictions is uniquely specified by
the original isomorphism, and conversely. No finiteness assumption is needed. -/
def componentIsoEquiv :
    letI := fun i => fullSubcategoryAction _ (p i)
    letI := fun i => fullSubcategoryAction _ (q i)
    (E.toModuleFunctor ≅ F.toModuleFunctor) ≃
      (∀ i, (E.restrictComponents k hM hN e u i).toModuleFunctor ≅
        (F.restrictComponents k hM hN e v i).toModuleFunctor) := by
  letI := fun i => fullSubcategoryAction _ (p i)
  letI := fun i => fullSubcategoryAction _ (q i)
  let X : OverOrbit k hM hN e := ⟨E, u⟩
  let Y : OverOrbit k hM hN e := ⟨F, v⟩
  let W := restrictionFunctor k hM hN e
  let U : (X ≅ Y) ≃ (E.toModuleFunctor ≅ F.toModuleFunctor) :=
    (fullyFaithfulInducedFunctor _).isoEquiv (X := X) (Y := Y)
  let V : (W.obj X ≅ W.obj Y) ≃ (∀ i, W.obj X i ≅ W.obj Y i) :=
    ⟨Pi.isoApp, Pi.isoMk, fun _ => rfl, fun _ => rfl⟩
  exact U.symm.trans <| (restrictionFullyFaithful k hM hN e).isoEquiv.trans <|
    V.trans (Equiv.piCongrRight fun i =>
      (fullyFaithfulInducedFunctor _).isoEquiv (X := W.obj X i) (Y := W.obj Y i))

/-- In particular, the bijection is given by restriction of the components. -/
theorem componentIsoEquiv_apply (a : E.toModuleFunctor ≅ F.toModuleFunctor)
    (i : ActionOrbit k hM) (x : (P i).FullSubcategory) :
    letI := fullSubcategoryAction _ (p i)
    letI := fullSubcategoryAction _ (q i)
    (((componentIsoEquiv k hM hN e E F u v a i).hom.hom.app x).hom) =
      a.hom.hom.app x.obj := rfl

/-- Module equivalences are isomorphic exactly when the orbit bijections agree and
the corresponding restrictions are isomorphic. -/
theorem iso_iff_components :
    Nonempty (E.toModuleFunctor ≅ F.toModuleFunctor) ↔
      ∃ w : E.orbitEquiv k hM hN = F.orbitEquiv k hM hN,
        letI := fun i => fullSubcategoryAction _ (p i)
        letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hN (F.orbitEquiv k hM hN i))
        ∀ i, Nonempty ((E.restrictComponents k hM hN _ w i).toModuleFunctor ≅
          (F.restrictComponents k hM hN _ rfl i).toModuleFunctor) := by
  let := fun i => fullSubcategoryAction _ (p i)
  let := fun i => fullSubcategoryAction _ (actionComponent.stable k hN (F.orbitEquiv k hM hN i))
  constructor
  · rintro ⟨a⟩
    have w := orbitEquiv_congr k hM hN (E := E) (F := F) (ModuleFunctor.forget.mapIso a)
    exact ⟨w, fun i => ⟨componentIsoEquiv k hM hN _ E F w rfl a i⟩⟩
  · rintro ⟨w, a⟩
    exact ⟨(componentIsoEquiv k hM hN _ E F w rfl).symm (fun i => (a i).some)⟩

end CatLib.ModuleEquivalence
