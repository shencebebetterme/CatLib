/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:53:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Finite.Linear


/-! # Bilinear functors on the linear tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (X : Type u) [SmallCategory X] [Preadditive X] [Linear k X]
  (Y : Type u) [SmallCategory Y] [Preadditive Y] [Linear k Y]
  (E : Type v) [Category.{u} E] [Preadditive E] [Linear k E]

abbrev forgetPair :=
  (linear k X (Lin k Y E)).ι ⋙ (Functor.whiskeringRight _ _ _).obj (linear k Y E).ι

variable {X Y E}

def separate (F : Lin k (LinearTensorProduct k X Y) E) : Lin k X (Lin k Y E) := by
  let H := exterior k X Y ⋙ F.obj
  let U := (linear k Y E).lift (Functor.curry.obj H) (fun A =>
    ⟨inferInstanceAs ((Prod.sectR A Y ⋙ exterior k X Y) ⋙ F.obj).Additive,
     inferInstanceAs (((Prod.sectR A Y ⋙ exterior k X Y) ⋙ F.obj).Linear k)⟩)
  refine ⟨U,⟨?_⟩,⟨?_⟩⟩
  · intro A B f g
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ?_))
    exact ((Prod.sectL X Z ⋙ exterior k X Y) ⋙ F.obj).map_add (f := f) (g := g)
  · intro A B f a
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ?_))
    exact ((Prod.sectL X Z ⋙ exterior k X Y) ⋙ F.obj).map_smul a f

variable (X Y E)

/-- Restrict to pairs and curry in the second slot. -/
def onPairs : Lin k (LinearTensorProduct k X Y) E ⥤ Lin k X (Lin k Y E) where
  obj := separate k
  map {F G} f := ObjectProperty.homMk {
    app A := ObjectProperty.homMk
      ((Functor.curry.map (Functor.whiskerLeft (exterior k X Y) f.hom)).app A)
    naturality A B g := ObjectProperty.hom_ext _
      ((Functor.curry.map (Functor.whiskerLeft (exterior k X Y) f.hom)).naturality g) }

abbrev underlying :=
  (linear k (LinearTensorProduct k X Y) E).ι ⋙
    (Functor.whiskeringLeft _ _ E).obj (exterior k X Y)

instance : (underlying k X Y E).Full where
  map_surjective {F G} α := by
    obtain ⟨β,h,_⟩ := LinearTensorProduct.existsUnique_natTrans k (F := F.obj) (G := G.obj) α
    exact ⟨ObjectProperty.homMk β,h⟩

instance : (underlying k X Y E).Faithful where
  map_injective {F G} {_ g} h := ObjectProperty.hom_ext _
    ((LinearTensorProduct.existsUnique_natTrans k (F := F.obj) (G := G.obj)
      (Functor.whiskerLeft _ g.hom)).unique h rfl)

instance : (onPairs k X Y E).Full :=
  have : (onPairs k X Y E ⋙ forgetPair k X Y E).Full :=
    inferInstanceAs (underlying k X Y E ⋙ Functor.curry).Full
  Functor.Full.of_comp_faithful _ (forgetPair k X Y E)

instance : (onPairs k X Y E).Faithful :=
  have : (onPairs k X Y E ⋙ forgetPair k X Y E).Faithful :=
    inferInstanceAs (underlying k X Y E ⋙ Functor.curry).Faithful
  Functor.Faithful.of_comp _ (forgetPair k X Y E)

variable {X Y E} in
theorem slices (H : Lin k X (Lin k Y E)) :
    let T := Functor.uncurry.obj ((forgetPair k X Y E).obj H)
    (∀ B, linear k X E (Prod.sectL X B ⋙ T)) ∧ (∀ A, linear k Y E (Prod.sectR A Y ⋙ T)) := by
  let U := (forgetPair k X Y E).obj H
  change (∀ B, linear k X E (Functor.curry.obj (Functor.uncurry.obj U) ⋙
      (evaluation Y E).obj B)) ∧
    (∀ A, linear k Y E ((Functor.curry.obj (Functor.uncurry.obj U)).obj A))
  rw [Functor.curry_obj_uncurry_obj]
  refine ⟨fun B => ⟨⟨?_⟩,⟨?_⟩⟩,fun A => (H.obj.obj A).property⟩
  · intro A C f g
    exact congrArg (fun t => t.hom.app B) (H.obj.map_add (f := f) (g := g))
  · intro A C f a
    exact congrArg (fun t => t.hom.app B) (H.obj.map_smul a f)

/-- The tensor product on enriched categories realizes currying
before imposing any finite colimit relations. -/
instance : (onPairs k X Y E).IsEquivalence where
  essSurj := ⟨fun H => by
    let U := (forgetPair k X Y E).obj H
    let T := Functor.uncurry.obj U
    have (B : Y) : (Prod.sectL X B ⋙ T).Additive := ((slices k H).1 B).1
    have (B : Y) : (Prod.sectL X B ⋙ T).Linear k := ((slices k H).1 B).2
    have (A : X) : (Prod.sectR A Y ⋙ T).Additive := ((slices k H).2 A).1
    have (A : X) : (Prod.sectR A Y ⋙ T).Linear k := ((slices k H).2 A).2
    exact ⟨⟨lift k T,inferInstance,inferInstance⟩,⟨(forgetPair k X Y E).preimageIso
      (Functor.curry.mapIso (exteriorLiftIso k T) ≪≫ Functor.currying.unitIso.symm.app U)⟩⟩⟩

end CatLib.Kelly.Finite
