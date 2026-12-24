/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:53:47 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ModelTerm

/-! # Insertion of a unit in a bar resolution in a monadic presentation
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe v
variable {D C : Type*} [Category.{v} D] [Category.{v} C]

section
variable {G : C ⥤ C} {F : D ⥤ D} {H : C ⥤ D} {ε : G ⟶ 𝟭 C} {σ : F ⟶ 𝟭 D}
  (p : Interchange ε σ H)

/-- Separate the outermost comparison, instead of the innermost one. -/
theorem Interchange.outer_iterate (n : ℕ) (X : C) :
    (outer F n (H.obj X)).hom ≫ (p.iterate (n+1) X).hom =
      F.map (p.iterate n X).hom ≫ p.iso.hom.app (term G n X) ≫ H.map (outer G n X).hom := by
  induction n generalizing X with
  | zero =>
    change 𝟙 _ ≫ (p.iso.hom.app X ≫ 𝟙 _) = F.map (𝟙 _) ≫ p.iso.hom.app X ≫ H.map (𝟙 _)
    simp
  | succ n ih =>
    erw [Interchange.iterate_succ p (n+1), ← outer_natural_assoc n (p.iso.hom.app X), ih (G.obj X),
      Interchange.iterate_succ p n X, F.map_comp, assoc]
    rfl

end

variable (T : Monad D) (e : C ≌ T.Algebra) {L : D ⥤ C} (a : L ⊣ e.functor ⋙ T.forget)
local notation "U" => (CategoryTheory.Equivalence.functor e ⋙ T.forget)
local notation "B" => (U) ⋙ L
local notation "F" => CategoryTheory.Equivalence.functor e
local notation "Y" => fun X => CategoryTheory.Functor.obj (F) X
local notation "P" => fun X n => MonadBar.term T (Monad.Algebra.A (Y X)) n
local notation "Q" => equivalent a (algebraAdjunction T) e (Iso.refl _)

theorem model_unit (X : C) :
    T.η.app ((U).obj X) ≫ T.forget.map ((Q).iso.hom.app X) = a.unit.app ((U).obj X) := by
  change _ ≫ T.forget.map (T.free.map (𝟙 _) ≫ freeComparison a (algebraAdjunction T)
    e (Iso.refl _) ((U).obj X)) = _
  rw [CategoryTheory.Functor.map_id, id_comp]
  have h := homEquiv_freeComparison a (algebraAdjunction T) e (Iso.refl _) ((U).obj X)
  erw [Adjunction.homEquiv_unit, Iso.refl_hom, NatTrans.id_app, comp_id] at h
  exact h

theorem modelFree_outer (X : C) (n : ℕ) :
    (modelFree T e a X n).hom =
      T.free.map (modelTerm T e a X n).hom ≫
        (Q).iso.hom.app (term (B) n X) ≫ (F).map (outer (B) n X).hom := by
  let b := algebraAdjunction T
  change (reducedFree b (Y X) n).hom ≫ ((Q).iterate (n+1) X).hom =
    T.free.map ((reducedTerm b (Y X) n).hom ≫ T.forget.map ((Q).iterate n X).hom) ≫ _
  rw [reducedFree_hom, assoc, Interchange.outer_iterate, T.free.map_comp, assoc]
  rfl

/-- The comparison carries the monad unit to insertion of the
outermost unit in the actual resolution by free objects. -/
theorem modelTerm_unit (X : C) (n : ℕ) :
    T.η.app (P X n) ≫ (modelTerm T e a X (n+1)).hom =
      (modelTerm T e a X n).hom ≫ a.unit.app ((U).obj (term (B) n X)) ≫
        (U).map (outer (B) n X).hom := by
  change T.η.app (P X n) ≫ T.forget.map (modelFree T e a X n).hom = _
  rw [modelFree_outer, T.forget.map_comp, T.forget.map_comp]
  change T.η.app (P X n) ≫ T.map (modelTerm T e a X n).hom ≫
    T.forget.map ((Q).iso.hom.app (term (B) n X)) ≫ _ = _
  erw [← T.η.naturality_assoc, ← assoc (T.η.app _), model_unit]
  rfl

end CatLib.Bar
