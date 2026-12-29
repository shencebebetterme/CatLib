/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:22:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceDescent
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Descending equivalences through trace radicals

Both equivalence functors send morphism classes to the classes of
their images. The unit and counit are the images of the original ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k C D V W : Type*} [Field k] [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (t : CyclicTrace k C V) (s : CyclicTrace k D W)
    (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive]
    (hf : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ t.radical X Y → e.functor.map f ∈ s.radical _ _)
    (hg : ∀ ⦃X Y : D⦄ (g : X ⟶ Y), g ∈ s.radical X Y → e.inverse.map g ∈ t.radical _ _)

/-- An equivalence carrying each trace radical into the other descends
to the actual categorical quotients. -/
abbrev descendEquivalence : t.Quot ≌ s.Quot where
  functor := t.descendFunctor e.functor s hf
  inverse := s.descendFunctor e.inverse t hg
  unitIso := NatIso.ofComponents (fun X => t.project.mapIso (e.unitIso.app X.as)) (by
    rintro X Y ⟨f⟩
    exact (t.project.map_comp _ _).symm.trans
      ((congrArg t.project.map (e.unitIso.hom.naturality f)).trans (t.project.map_comp _ _)))
  counitIso := NatIso.ofComponents (fun X => s.project.mapIso (e.counitIso.app X.as)) (by
    rintro X Y ⟨f⟩
    exact (s.project.map_comp _ _).symm.trans
      ((congrArg s.project.map (e.counitIso.hom.naturality f)).trans (s.project.map_comp _ _)))
  functor_unitIso_comp X := by
    have h := congrArg s.project.map (e.functor_unitIso_comp X.as)
    rw [s.project.map_comp, s.project.map_id] at h
    exact h

section Square
open MonoidalCategory Functor.LaxMonoidal

variable (F : C ⥤ D) [F.Additive]
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ t.radical X Y → F.map f ∈ s.radical _ _)

/-- Projection commutes with descent on the nose. -/
def descendIso : t.project ⋙ t.descendFunctor F s h ≅ F ⋙ s.project := Iso.refl _

variable [MonoidalCategory C] [MonoidalCategory D] [TensorStable t.relation]
    [MonoidalCategory s.Quot] [s.project.Monoidal] [F.Monoidal]

/-- The square is monoidal even if the target quotient uses a different
presentation of its tensor product with nontrivial projection tensorators. -/
instance : NatTrans.IsMonoidal (t.descendIso s F h).hom where
  unit := by
    rw [comp_ε]
    change (_ ≫ (t.descendFunctor F s h).map (𝟙 _)) ≫ 𝟙 _ = _
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  tensor X Y := by
    rw [comp_μ]
    change (_ ≫ (t.descendFunctor F s h).map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id,
      id_tensorHom_id, Category.id_comp]
    rfl

end Square
end CatLib.CyclicTrace
