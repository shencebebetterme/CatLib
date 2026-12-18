/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:09:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Lift

/-! # Modules are invariant under lifting -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
variable [T.Exact]
attribute [local instance] Exact.preserves

def flattenObj (X : T.lift.Module) : T.Module where
  obj i := (X.obj i).A
  act {i j} a := T.π a (X.obj j) ≫ (X.act a).f
  unit i := by
    have e := congrArg Monad.Algebra.Hom.f (X.unit i)
    exact (Category.assoc _ _ _).symm.trans e
  mul {i j k} a b c p := by
    have e : ((T.arrow a).map (X.act b)).f ≫ (X.act a).f =
        (T.compose a b p (X.obj k)).f ≫ (X.act c).f :=
      congrArg Monad.Algebra.Hom.f (X.mul a b p)
    erw [Functor.map_comp,Category.assoc,← T.π_map_assoc,e,T.π_compose_assoc,T.partial_fac_assoc]

def flatten : T.lift.Module ⥤ T.Module where
  obj := T.flattenObj
  map {X Y} f := ⟨fun i => (f.f i).f,by
    intro i j a
    have e : ((T.arrow a).map (f.f j)).f ≫ (Y.act a).f = (X.act a).f ≫ (f.f i).f :=
      congrArg Monad.Algebra.Hom.f (f.comm a)
    change (T.F a).map (f.f j).f ≫ T.π a (Y.obj j) ≫ (Y.act a).f =
      (T.π a (X.obj j) ≫ (X.act a).f) ≫ _
    erw [← T.π_map_assoc,e,Category.assoc]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem flatten_id (X : T.lift.Module) (i : D) :
    (T.flatten.obj X).act (𝟙 i) = (X.obj i).a := by
  change T.π (𝟙 i) (X.obj i) ≫ (X.act _).f = _
  have e : (T.insert (X.obj i)).f ≫ (X.act (𝟙 i)).f = 𝟙 _ :=
    congrArg Monad.Algebra.Hom.f (X.unit i)
  rw [← T.π_insert,Category.assoc,e,Category.comp_id]

instance : T.flatten.Faithful where
  map_injective {_ _} _ _ h := Module.Hom.ext (funext fun i =>
    Monad.Algebra.Hom.ext (congrArg (fun u => u.f i) h))

instance : T.flatten.Full where
  map_surjective {X Y} f := by
    let g (i : D) : X.obj i ⟶ Y.obj i := ⟨f.f i,by
      have h := f.comm (𝟙 i)
      rw [T.flatten_id,T.flatten_id] at h
      exact h⟩
    refine ⟨⟨g,?_⟩,rfl⟩
    intro i j a
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (T.π a (X.obj j))).mp
    change T.π a (X.obj j) ≫ ((T.arrow a).map (g j)).f ≫ (Y.act a).f =
      T.π a (X.obj j) ≫ (X.act a).f ≫ (g i).f
    erw [T.π_map_assoc,← Category.assoc (T.π a (X.obj j))]
    exact f.comm a

def sharpAct (X : T.Module) (a : j ⟶ i) :
    (T.arrow a).obj (X.fiber j) ⟶ X.fiber i :=
  T.descend a _ _ (X.act a) (X.mul a (𝟙 j) (Category.id_comp a)).symm
    (X.mul (𝟙 i) a (Category.comp_id a))

@[reassoc] theorem π_sharpAct (X : T.Module) (a : j ⟶ i) :
    T.π a (X.fiber j) ≫ (T.sharpAct X a).f = X.act a := T.π_descend ..

def sharp (X : T.Module) : T.lift.Module where
  obj := X.fiber
  act a := T.sharpAct X a
  unit i := by
    apply Monad.Algebra.Hom.ext
    change ((T.unit i).app (X.obj i) ≫ T.π (𝟙 i) (X.fiber i)) ≫
      (T.sharpAct X _).f = 𝟙 _
    erw [Category.assoc,T.π_sharpAct,X.unit]
  mul {i j k} a b c p := by
    apply T.compose_ext a b (X.fiber k)
    change (T.F a).map (T.π b (X.fiber k)) ≫ T.π a ((T.arrow b).obj (X.fiber k)) ≫ ((T.arrow a).map (T.sharpAct X b)).f ≫
      (T.sharpAct X a).f =
      (T.F a).map (T.π b (X.fiber k)) ≫ T.π a ((T.arrow b).obj (X.fiber k)) ≫ (T.compose a b p (X.fiber k)).f ≫ (T.sharpAct X c).f
    erw [T.π_map_assoc,← Category.assoc,← Functor.map_comp,T.π_sharpAct,
      T.π_sharpAct,T.π_compose_assoc,T.partial_fac_assoc,T.π_sharpAct,X.mul a b p]
    rfl

variable {T} in
def moduleIso {X Y : T.Module} (e : ∀ i, X.obj i ≅ Y.obj i)
    (h : ∀ {i j : D} (a : j ⟶ i), (T.F a).map (e j).hom ≫ Y.act a = X.act a ≫ (e i).hom) :
    X ≅ Y where
  hom := ⟨fun i => (e i).hom,h⟩
  inv := ⟨fun i => (e i).inv,by
    intro i j a
    apply (cancel_mono (e i).hom).mp
    rw [Category.assoc,← h,← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,
      CategoryTheory.Functor.map_id,Category.id_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
  hom_inv_id := Module.Hom.ext (funext fun i => (e i).hom_inv_id)
  inv_hom_id := Module.Hom.ext (funext fun i => (e i).inv_hom_id)

instance : T.flatten.EssSurj where
  mem_essImage X := ⟨T.sharp X,⟨moduleIso (X := T.flatten.obj (T.sharp X)) (Y := X)
    (fun _ => Iso.refl _) (by
      intro i j a
      rw [Iso.refl_hom,Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
      exact (T.π_sharpAct X a).symm)⟩⟩

/-- Proposition 2.12. -/
instance : T.flatten.IsEquivalence := {}

def moduleEquivalence : T.lift.Module ≌ T.Module := T.flatten.asEquivalence

end CatLib.Polyad
