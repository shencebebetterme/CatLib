/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:37:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneStages

/-! # Gluing functors on a directed family of full subcategories

For each object choose a stage containing it. Compute morphisms in any
common stage, using the specified transition isomorphisms. Their cocycle
identity makes the choice of a common stage immaterial.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {P E : Type*} [Category* P] [Category* E]
    {I : Type*} [SemilatticeSup I] {Q : I → ObjectProperty P}

/-- Descent data for a functor on a directed union. -/
structure DirectedGluing (Q : I → ObjectProperty P) (E : Type*) [Category* E] where
  mono : Monotone Q
  cover : ∀ X, ∃ i, Q i X
  F : ∀ i, (Q i).FullSubcategory ⥤ E
  step : ∀ {i j} (h : i ≤ j) (X : (Q i).FullSubcategory),
    (F i).obj X ≅ (F j).obj ⟨X.obj, mono h _ X.property⟩
  natural : ∀ {i j} (h : i ≤ j) {X Y : (Q i).FullSubcategory} (f : X ⟶ Y),
    (F i).map f ≫ (step h Y).hom =
      (step h X).hom ≫ (F j).map ((ObjectProperty.ιOfLE (mono h)).map f)
  cocycle : ∀ {i j l} (h : i ≤ j) (g : j ≤ l) (X : (Q i).FullSubcategory),
    (step h X).hom ≫ (step g ⟨X.obj,mono h _ X.property⟩).hom = (step (h.trans g) X).hom

namespace DirectedGluing
variable (S : DirectedGluing Q E)

def base (X : P) : I := (S.cover X).choose
def source (X : P) : (Q (S.base X)).FullSubcategory := ⟨X, (S.cover X).choose_spec⟩
def obj (X : P) : E := (S.F (S.base X)).obj (S.source X)

/-- Compare a chosen base with any stage containing X. -/
def compare (i : I) (X : (Q i).FullSubcategory) : S.obj X.obj ≅ (S.F i).obj X :=
  (S.step (le_sup_left : S.base X.obj ≤ S.base X.obj ⊔ i) (S.source X.obj)) ≪≫
    (S.step (le_sup_right : i ≤ S.base X.obj ⊔ i) X).symm

lemma compare_step {i j : I} (h : i ≤ j) (X : (Q i).FullSubcategory) :
    (S.compare i X).hom ≫ (S.step h X).hom =
      (S.compare j ⟨X.obj,S.mono h _ X.property⟩).hom := by
  let a := S.base X.obj
  have e : a ⊔ i ≤ a ⊔ j := sup_le_sup_left h _
  let h₁ : i ≤ a ⊔ i := le_sup_right
  let h₂ : j ≤ a ⊔ j := le_sup_right
  let h₃ : a ≤ a ⊔ i := le_sup_left
  let h₄ : a ≤ a ⊔ j := le_sup_left
  let Y : (Q j).FullSubcategory := ⟨X.obj,S.mono h _ X.property⟩
  apply (cancel_mono (S.step h₂ Y).hom).mp
  rw [Category.assoc, S.cocycle h h₂ X]
  change ((S.step h₃ (S.source X.obj)).hom ≫ (S.step h₁ X).inv) ≫
    (S.step (h₁.trans e) X).hom = ((S.step h₄ (S.source X.obj)).hom ≫ (S.step h₂ Y).inv) ≫ _
  rw [← S.cocycle h₁ e X, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact S.cocycle h₃ e (S.source X.obj)

def mapAt {X Y : P} (f : X ⟶ Y) (i : I) (x : Q i X) (y : Q i Y) : S.obj X ⟶ S.obj Y :=
  (S.compare i ⟨X,x⟩).hom ≫ (S.F i).map (ObjectProperty.homMk f) ≫ (S.compare i ⟨Y,y⟩).inv

lemma mapAt_le {X Y : P} (f : X ⟶ Y) {i j : I} (h : i ≤ j) (x : Q i X) (y : Q i Y) :
    S.mapAt f i x y = S.mapAt f j (S.mono h _ x) (S.mono h _ y) := by
  let A : (Q i).FullSubcategory := ⟨X,x⟩
  let B : (Q i).FullSubcategory := ⟨Y,y⟩
  let r : A ⟶ B := ObjectProperty.homMk f
  apply (cancel_mono (S.compare j ⟨Y,S.mono h _ y⟩).hom).mp
  unfold mapAt
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← S.compare_step h A, ← S.compare_step h B, Category.assoc,
    Iso.inv_hom_id_assoc, S.natural h r]
  rfl

def map {X Y : P} (f : X ⟶ Y) : S.obj X ⟶ S.obj Y :=
  S.mapAt f (S.base X ⊔ S.base Y)
    (S.mono le_sup_left _ (S.source X).property)
    (S.mono le_sup_right _ (S.source Y).property)

lemma map_eq {X Y : P} (f : X ⟶ Y) (i : I) (x : Q i X) (y : Q i Y) :
    S.map f = S.mapAt f i x y := by
  unfold map
  exact (S.mapAt_le f (le_sup_left : _ ≤ _ ⊔ i) _ _).trans
    (S.mapAt_le f le_sup_right x y).symm

/-- The glued functor. -/
def glue : P ⥤ E where
  obj := S.obj
  map := S.map
  map_id X := by
    rw [S.map_eq _ _ (S.source X).property (S.source X).property]
    change _ ≫ (S.F _).map (𝟙 (S.source X)) ≫ _ = _
    simp
    rfl
  map_comp {X Y Z} f g := by
    let i := S.base X ⊔ S.base Y ⊔ S.base Z
    have x := S.mono (show S.base X ≤ i from le_sup_left.trans le_sup_left) _ (S.source X).property
    have y := S.mono (show S.base Y ≤ i from le_sup_right.trans le_sup_left) _ (S.source Y).property
    have z := S.mono (show S.base Z ≤ i from le_sup_right) _ (S.source Z).property
    rw [S.map_eq _ i x z, S.map_eq f i x y, S.map_eq g i y z]
    let a : (⟨X,x⟩ : (Q i).FullSubcategory) ⟶ ⟨Y,y⟩ := ObjectProperty.homMk f
    let b : (⟨Y,y⟩ : (Q i).FullSubcategory) ⟶ ⟨Z,z⟩ := ObjectProperty.homMk g
    change _ ≫ (S.F i).map (a ≫ b) ≫ _ = _
    simp only [mapAt, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rfl

/-- The glued functor restricts to the specified functor at each stage. -/
def comparison (i : I) : (Q i).ι ⋙ S.glue ≅ S.F i :=
  NatIso.ofComponents (S.compare i) (by
    intro X Y f
    change S.map f.hom ≫ _ = _
    rw [S.map_eq f.hom i X.property Y.property]
    simp only [mapAt, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

end DirectedGluing
end CatLib
