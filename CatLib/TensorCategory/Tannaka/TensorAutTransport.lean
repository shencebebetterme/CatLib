/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:38:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReflectTransformation
public import Mathlib.CategoryTheory.Endomorphism

/-! # Tensor automorphism groups under composition

Postcomposition by a fully faithful tensor functor and precomposition
by a tensor equivalence preserve the automorphism group. Both maps are
defined by ordinary whiskering on the underlying transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.TensorAut
open CategoryTheory Functor
set_option backward.isDefEq.respectTransparency false

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]

local notation "T(" F ")" => Aut (LaxMonoidalFunctor.of F)

section
variable {F : A ⥤ B} [F.Monoidal]

/-- Forget the monoidality of a tensor automorphism. -/
def plain (a : T(F)) : F ≅ F where
  hom := a.asIso.hom.hom
  inv := a.asIso.inv.hom
  hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom a.asIso.hom_inv_id
  inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom a.asIso.inv_hom_id

instance (a : T(F)) : (plain a).hom.IsMonoidal := a.asIso.hom.isMonoidal

theorem ext {a b : T(F)} (h : ∀ X, (plain a).hom.app X = (plain b).hom.app X) : a = b :=
  Aut.ext (Iso.ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext h))))

/-- Whisker a tensor automorphism on the right. -/
def post (J : B ⥤ C) [J.Monoidal] : T(F) →* T(F ⋙ J) where
  toFun a := by
    let : (isoWhiskerRight (plain a) J).hom.IsMonoidal :=
      inferInstanceAs (whiskerRight (plain a).hom J).IsMonoidal
    exact Aut.of (LaxMonoidalFunctor.isoMk (isoWhiskerRight (plain a) J))
  map_one' := by
    apply ext
    intro X
    exact J.map_id (F.obj X)
  map_mul' a b := by
    apply ext
    intro X
    exact J.map_comp ((plain b).hom.app X) ((plain a).hom.app X)

/-- Fully faithful postcomposition gives an isomorphism on automorphism groups. -/
def postEquiv (F : A ⥤ B) [F.Monoidal] (J : B ⥤ C) [J.Monoidal] [J.Full] [J.Faithful] :
    T(F) ≃* T(F ⋙ J) := by
  refine MulEquiv.ofBijective (post J) ⟨?_, ?_⟩
  · intro a b hab
    apply ext
    intro X
    apply J.map_injective
    exact congrArg (fun z => (plain z).hom.app X) hab
  · intro a
    obtain ⟨i, ⟨hi, eq⟩, _⟩ := existsUnique_monoidalIso_of_whiskerRight J (plain a)
    exact ⟨Aut.of (LaxMonoidalFunctor.isoMk i), Aut.ext (Iso.ext (LaxMonoidalFunctor.hom_ext eq))⟩
end

variable {F : B ⥤ C} [F.Monoidal]

/-- Whisker a tensor automorphism on the left. -/
def pre (L : A ⥤ B) [L.Monoidal] : T(F) →* T(L ⋙ F) where
  toFun a := by
    let : (isoWhiskerLeft L (plain a)).hom.IsMonoidal :=
      inferInstanceAs (whiskerLeft L (plain a).hom).IsMonoidal
    exact Aut.of (LaxMonoidalFunctor.isoMk (isoWhiskerLeft L (plain a)))
  map_one' := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

theorem pre_surjective (E : A ≌ B) [E.functor.Monoidal] :
    Function.Surjective (pre (F := F) E.functor) := by
  let := E.inverseMonoidal
  let i : E.inverse ⋙ E.functor ⋙ F ≅ F :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight E.counitIso F ≪≫ F.leftUnitor
  have hi : i.hom.IsMonoidal := by
    change ((Functor.associator E.inverse E.functor F).inv ≫
      whiskerRight E.counit F ≫ F.leftUnitor.hom).IsMonoidal
    infer_instance
  have comp (Y : B) : i.hom.app Y = F.map (E.counit.app Y) := by
    change 𝟙 _ ≫ F.map (E.counit.app Y) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  intro a
  let b : F ≅ F := i.symm ≪≫ isoWhiskerLeft E.inverse (plain a) ≪≫ i
  have hb : b.hom.IsMonoidal := by
    change (i.inv ≫ whiskerLeft E.inverse (plain a).hom ≫ i.hom).IsMonoidal
    infer_instance
  refine ⟨Aut.of (LaxMonoidalFunctor.isoMk b), ext fun X => ?_⟩
  apply (cancel_epi (i.hom.app (E.functor.obj X))).mp
  change i.hom.app _ ≫ i.inv.app _ ≫ (plain a).hom.app (E.inverse.obj (E.functor.obj X)) ≫
    i.hom.app _ = i.hom.app _ ≫ (plain a).hom.app X
  rw [Iso.hom_inv_id_app_assoc, comp, E.counit_app_functor]
  exact ((plain a).hom.naturality (E.unitInv.app X)).symm

/-- Precomposition by a tensor equivalence induces an isomorphism of groups. -/
def preEquiv (E : A ≌ B) [E.functor.Monoidal] (F : B ⥤ C) [F.Monoidal] :
    T(F) ≃* T(E.functor ⋙ F) := by
  refine MulEquiv.ofBijective (pre E.functor) ⟨?_, pre_surjective E⟩
  intro a b eq
  apply ext
  intro Y
  have app : (plain a).hom.app (E.functor.obj (E.inverse.obj Y)) =
      (plain b).hom.app (E.functor.obj (E.inverse.obj Y)) :=
    congrArg (fun z => (plain z).hom.app (E.inverse.obj Y)) eq
  apply (cancel_epi (F.map (E.counit.app Y))).mp
  exact ((plain a).hom.naturality (E.counit.app Y)).trans
    ((congrArg (· ≫ F.map (E.counit.app Y)) app).trans
      ((plain b).hom.naturality (E.counit.app Y)).symm)

end CatLib.Tannaka.TensorAut
