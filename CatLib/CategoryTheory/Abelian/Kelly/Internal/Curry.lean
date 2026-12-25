/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:50:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Internal.Colimits
public import Mathlib.CategoryTheory.Functor.Currying


/-! # Currying a separately right exact bilinear functor
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Internal
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w v₁ v₂ v₃ u₁ u₂ u₃
variable (k : Type u) [CommRing k]
  (C : Type u₁) (D : Type u₂) (E : Type u₃)
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [Linear k C] [Linear k D] [Linear k E]

variable [HasFiniteColimits E]

theorem exact_iff (F : C ⥤ Rex k D E) :
    rightExact k C _ F ↔ ∀ Y, rightExact k C E (F ⋙ ev k D E Y) := by
  constructor
  · intro h Y
    exact comp (F := F) (G := ev k D E Y) h ⟨inferInstance,inferInstance⟩
  · intro h
    constructor
    · have : PreservesFiniteColimits (F ⋙ (rightExact k D E).ι) :=
        preservesFiniteColimits_of_evaluation _ (fun Y => (h Y).1)
      exact preservesFiniteColimits_of_reflects_of_preserves F (rightExact k D E).ι
    · refine ⟨fun {X X'} f a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Y => ?_))⟩
      have : (F ⋙ ev k D E Y).Linear k := (h Y).2
      exact (F ⋙ ev k D E Y).map_smul a f

variable {k C D E}

/-- Slice a functor into right exact functors one object at a time. -/
def curried (T : Birex k C D E) : Rex k C (Rex k D E) :=
  ⟨(rightExact k D E).lift (Functor.curry.obj T.obj) T.property.2,
    (exact_iff k C D E _).mpr T.property.1⟩

variable (k C D E)

def curry : Birex k C D E ⥤ Rex k C (Rex k D E) where
  obj := curried
  map {T U} f := ObjectProperty.homMk {
    app X := ObjectProperty.homMk ((Functor.curry.map f.hom).app X)
    naturality X Y g := ObjectProperty.hom_ext _ ((Functor.curry.map f.hom).naturality g) }

abbrev underlying : Rex k C (Rex k D E) ⥤ C ⥤ D ⥤ E :=
  (rightExact k C _).ι ⋙ (Functor.whiskeringRight _ _ _).obj (rightExact k D E).ι

instance : (curry k C D E).Full := by
  have : (curry k C D E ⋙ underlying k C D E).Full :=
    inferInstanceAs ((bilinear k C D E).ι ⋙ Functor.curry).Full
  exact Functor.Full.of_comp_faithful _ (underlying k C D E)

instance : (curry k C D E).Faithful := by
  have : (curry k C D E ⋙ underlying k C D E).Faithful :=
    inferInstanceAs ((bilinear k C D E).ι ⋙ Functor.curry).Faithful
  exact Functor.Faithful.of_comp _ (underlying k C D E)

def uncurried (F : Rex k C (Rex k D E)) : Birex k C D E :=
  ⟨Functor.uncurry.obj ((underlying k C D E).obj F),by
    let T := Functor.uncurry.obj ((underlying k C D E).obj F)
    change (∀ Y, rightExact k C E (Functor.curry.obj T ⋙ (evaluation D E).obj Y)) ∧
      (∀ X, rightExact k D E ((Functor.curry.obj T).obj X))
    rw [show Functor.curry.obj T = _ from
      Functor.curry_obj_uncurry_obj ((underlying k C D E).obj F)]
    exact ⟨(exact_iff k C D E _).mp F.property,fun X => (F.obj.obj X).property⟩⟩

instance : (curry k C D E).IsEquivalence where
  essSurj := ⟨fun F => ⟨uncurried k C D E F,
    ⟨(underlying k C D E).preimageIso
      (Functor.currying.unitIso.symm.app ((underlying k C D E).obj F))⟩⟩⟩

/-- The second equivalence of (3) in López Franco. -/
def closed : Birex k C D E ≌ Rex k C (Rex k D E) :=
  (curry k C D E).asEquivalence

instance : (curry k C D E).Additive where
  map_add := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))))

instance : (curry k C D E).Linear k where
  map_smul _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))))

end CatLib.Kelly.Internal
