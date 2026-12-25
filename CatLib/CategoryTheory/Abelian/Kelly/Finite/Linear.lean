/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:52:42 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Internal.Curry
public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Lift


/-! # Linear functors and restriction to generators
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Finite
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w v₁ v₂ v₃ u₁ u₂ u₃
variable (k : Type u) [CommRing k]
  (C : Type u₁) (D : Type u₂) (E : Type u₃)
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [Linear k C] [Linear k D] [Linear k E]

/-- Linear functors without exactness conditions. -/
def linear : ObjectProperty (C ⥤ D) := fun F => F.Additive ∧ F.Linear k

abbrev Lin := (linear k C D).FullSubcategory

instance (F : Lin k C D) : F.obj.Additive := F.property.1
instance (F : Lin k C D) : F.obj.Linear k := F.property.2

variable {C D E}

def post (F : D ⥤ E) [F.Additive] [F.Linear k] (C : Type*) [Category* C] [Preadditive C]
    [Linear k C] : Lin k C D ⥤ Lin k C E :=
  (linear k C E).lift
    ((linear k C D).ι ⋙ (Functor.whiskeringRight _ _ _).obj F)
    (fun G => ⟨inferInstanceAs (G.obj ⋙ F).Additive,
      inferInstanceAs ((G.obj ⋙ F).Linear k)⟩)

theorem post_equivalence (F : D ⥤ E) [F.Additive] [F.Linear k] [F.IsEquivalence] :
    (post k F C).IsEquivalence := by
  have : (post k F C ⋙ (linear k C E).ι).Full :=
    inferInstanceAs ((linear k C D).ι ⋙ (Functor.whiskeringRight _ _ _).obj F).Full
  have : (post k F C ⋙ (linear k C E).ι).Faithful :=
    inferInstanceAs ((linear k C D).ι ⋙ (Functor.whiskeringRight _ _ _).obj F).Faithful
  refine ⟨Functor.Faithful.of_comp _ (linear k C E).ι,
    Functor.Full.of_comp_faithful _ (linear k C E).ι,⟨fun H => ?_⟩⟩
  have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  let G := F.asEquivalence.inverse
  exact ⟨⟨H.obj ⋙ G,inferInstanceAs (H.obj ⋙ G).Additive,
    inferInstanceAs ((H.obj ⋙ G).Linear k)⟩,
    ⟨ObjectProperty.isoMk _ (Functor.isoWhiskerLeft H.obj F.asEquivalence.counitIso)⟩⟩

section
variable {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {P : Type v} [Category.{u} P] [Preadditive P] [Linear k P] [HasFiniteColimits P]
  (i : X ⥤ P) [i.Additive] [i.Linear k]
  (A : Type w) [Category.{u} A] [Preadditive A] [Linear k A] [HasFiniteColimits A]

/-- Restriction to a generating family. -/
def onGenerators : Rex k P A ⥤ Lin k X A :=
  (linear k X A).lift
    ((rightExact k P A).ι ⋙ (Functor.whiskeringLeft _ _ _).obj i)
    (fun G => by
      have := Pairs.additive _ G.property.1
      have : G.obj.Linear k := G.property.2
      exact ⟨inferInstanceAs (i ⋙ G.obj).Additive,
        inferInstanceAs ((i ⋙ G.obj).Linear k)⟩)

instance : (onGenerators k i A).Linear k := ⟨fun _ _ => rfl⟩

instance : (onGenerators k i A).Additive where
  map_add := rfl

end

end CatLib.Kelly.Finite
