/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:20:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.TensorCategory.Module.RegularModuleFunctors

/-! # Restriction between stable full subcategories

Restriction acts on equivariant natural transformations and preserves
equivalences that identify the two subcategories. Restricting both
lineators directly makes identity and composition hold by definition.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [MonoidalLeftAction C M] [Category* N] [MonoidalLeftAction C N]
    {P : ObjectProperty M} {Q : ObjectProperty N}
    (p : IsModuleSubcategory C P) (q : IsModuleSubcategory C Q)

namespace ModuleFunctor

/-- Restrict the functor and its lineator to a pair of stable full subcategories. -/
def restrict (F : ModuleFunctor C M N) (hf : ∀ m : P.FullSubcategory, Q (F.toFunctor.obj m.obj)) :
    letI := fullSubcategoryAction P p
    letI := fullSubcategoryAction Q q
    ModuleFunctor C P.FullSubcategory Q.FullSubcategory := by
  letI := fullSubcategoryAction P p
  letI := fullSubcategoryAction Q q
  let R := Q.lift (P.ι ⋙ F.toFunctor) hf
  letI : R.LeftLinear C := {
    μₗ X m := Q.homMk (μₗ F.toFunctor X m.obj)
    μₗ_naturality_left f m := Q.hom_ext (μₗ_naturality_left F.toFunctor f m.obj)
    μₗ_naturality_right X _ _ f := Q.hom_ext (μₗ_naturality_right F.toFunctor X f.hom)
    μₗ_associativity X Y m := Q.hom_ext (μₗ_associativity F.toFunctor X Y m.obj)
    μₗ_unitality m := Q.hom_ext (μₗ_unitality F.toFunctor m.obj)
    δₗ X m := Q.homMk (δₗ F.toFunctor X m.obj)
    δₗ_naturality_left f m := Q.hom_ext (δₗ_naturality_left F.toFunctor f m.obj)
    δₗ_naturality_right X _ _ f := Q.hom_ext (δₗ_naturality_right F.toFunctor X f.hom)
    δₗ_associativity X Y m := Q.hom_ext (δₗ_associativity F.toFunctor X Y m.obj)
    δₗ_unitality_inv m := Q.hom_ext (δₗ_unitality_inv F.toFunctor m.obj)
    μₗ_comp_δₗ X m := Q.hom_ext (μₗ_comp_δₗ F.toFunctor X m.obj)
    δₗ_comp_μₗ X m := Q.hom_ext (δₗ_comp_μₗ F.toFunctor X m.obj) }
  exact ⟨R⟩

variable {F G : ModuleFunctor C M N} (hf : ∀ m : P.FullSubcategory, Q (F.toFunctor.obj m.obj))
    (hg : ∀ m : P.FullSubcategory, Q (G.toFunctor.obj m.obj))

/-- Restrict a transformation by taking its components on the full source. -/
def restrictHom (a : F ⟶ G) :
    letI := fullSubcategoryAction P p
    letI := fullSubcategoryAction Q q
    restrict p q F hf ⟶ restrict p q G hg := by
  letI := fullSubcategoryAction P p
  letI := fullSubcategoryAction Q q
  exact {
    hom := { app m := Q.homMk (a.hom.app m.obj)
             naturality i j f := Q.hom_ext (a.hom.naturality f.hom) }
    comm X m := Q.hom_ext (a.comm X m.obj) }

/-- A module natural isomorphism induces one between the restrictions. -/
def restrictIso (a : F ≅ G) :
    letI := fullSubcategoryAction P p
    letI := fullSubcategoryAction Q q
    restrict p q F hf ≅ restrict p q G hg := by
  letI := fullSubcategoryAction P p
  letI := fullSubcategoryAction Q q
  exact {
    hom := restrictHom p q hf hg a.hom
    inv := restrictHom p q hg hf a.inv
    hom_inv_id := Hom.ext (NatTrans.ext (funext fun m =>
      Q.hom_ext ((forget.mapIso a).hom_inv_id_app m.obj)))
    inv_hom_id := Hom.ext (NatTrans.ext (funext fun m =>
      Q.hom_ext ((forget.mapIso a).inv_hom_id_app m.obj))) }

/-- The restriction followed by inclusion is the original functor on the subcategory. -/
def restrictInclusion :
    letI := fullSubcategoryAction P p
    letI := fullSubcategoryAction Q q
    (restrict p q F hf).comp (fullSubcategoryModuleInclusion Q q) ≅
      (fullSubcategoryModuleInclusion P p).comp F := by
  letI := fullSubcategoryAction P p
  letI := fullSubcategoryAction Q q
  let R := (restrict p q F hf).comp (fullSubcategoryModuleInclusion Q q)
  let S := (fullSubcategoryModuleInclusion P p).comp F
  let a : R.toFunctor ≅ S.toFunctor := Iso.refl _
  have h : IsModuleNatTrans C a.hom := by
    intro X m
    change (𝟙 _ ≫ μₗ F.toFunctor X m.obj) ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 (F.toFunctor.obj m.obj) ≫ μₗ F.toFunctor X m.obj ≫ F.toFunctor.map (𝟙 _)
    simp
  exact isoMk a h (IsModuleNatTrans.inv a h)

end ModuleFunctor

/-- Restrict an equivalence which preserves and reflects membership.
Only the target property needs to be closed under isomorphisms. -/
def ModuleEquivalence.restrict [Q.IsClosedUnderIsomorphisms] (E : ModuleEquivalence C M N)
    (h : ∀ m, Q (E.toFunctor.obj m) ↔ P m) :
    letI := fullSubcategoryAction P p
    letI := fullSubcategoryAction Q q
    ModuleEquivalence C P.FullSubcategory Q.FullSubcategory := by
  letI := fullSubcategoryAction P p
  letI := fullSubcategoryAction Q q
  let F := ModuleFunctor.restrict p q E.toModuleFunctor (fun m => (h _).mpr m.property)
  refine { toModuleFunctor := F, isEquivalence := ?_ }
  let : (F.toFunctor ⋙ Q.ι).Full := inferInstanceAs (P.ι ⋙ E.toFunctor).Full
  let : (F.toFunctor ⋙ Q.ι).Faithful := inferInstanceAs (P.ι ⋙ E.toFunctor).Faithful
  refine {
    full := Functor.Full.of_comp_faithful _ Q.ι
    faithful := Functor.Faithful.of_comp _ Q.ι
    essSurj := ⟨fun n => ?_⟩ }
  let m := E.toFunctor.objPreimage n.obj
  let e := E.toFunctor.objObjPreimageIso n.obj
  exact ⟨⟨m, (h m).mp (Q.prop_of_iso e.symm n.property)⟩, ⟨Q.isoMk e⟩⟩

end CatLib
