/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:45:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossingSquareRotate
public import Mathlib.CategoryTheory.Monoidal.Category

/-! # Relative crossings with a product of two functors

When a functor on pairs factors as the second functor tensored with the
first, a crossing with each pair splits into crossings with the factors.
The single mixed diagram asks that these commute with the interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open RelativeHalfBraiding Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
  {L : C ⥤ P} {R : D ⥤ P} [L.Monoidal] [R.Monoidal]

/-- Exchange the middle two objects in a product with a prescribed interchange. -/
def interchangeMap (A : P) {B S : P} (T : P) (s : B ⊗ S ≅ S ⊗ B) :
    (A ⊗ B) ⊗ S ⊗ T ⟶ (A ⊗ S) ⊗ B ⊗ T :=
  (α_ _ _ _).hom ≫ A ◁ ((α_ _ _ _).inv ≫ s.hom ▷ T ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv

/-- The relative crossings with the factors pass through an interchange
if they pass through the middle two strands. -/
theorem CrossingSquare.interchangeMap {A B S T X : P}
    (a : X ⊗ A ≅ A ⊗ X) (b : X ⊗ B ≅ B ⊗ X) (c : X ⊗ S ≅ S ⊗ X) (d : X ⊗ T ≅ T ⊗ X)
    {s : B ⊗ S ≅ S ⊗ B} (h : CrossingSquare (crossTests b c) (crossTests c b) s.hom) :
    CrossingSquare (crossTests (crossTests a b) (crossTests c d))
      (crossTests (crossTests a c) (crossTests b d)) (CatLib.interchangeMap A T s) := by
  have e := (associator a b (crossTests c d)).comp
    (((refl a).tensor ((associator b c d).symm.comp
      ((h.tensor (refl d)).comp (associator c b d)))).comp (associator a c (crossTests b d)).symm)
  simpa only [id_tensorHom, tensorHom_id, CatLib.interchangeMap] using e

/-- Interchange of two monoidal functors, normalized at the units. -/
structure PairInterchange (L : C ⥤ P) (R : D ⥤ P) [L.Monoidal] [R.Monoidal] where
  swap (X : C) (Y : D) : L.obj X ⊗ R.obj Y ≅ R.obj Y ⊗ L.obj X
  left_unit (Y : D) : ε L ▷ R.obj Y ≫ (swap (𝟙_ C) Y).hom =
    (λ_ _).hom ≫ (ρ_ _).inv ≫ R.obj Y ◁ ε L
  right_unit (X : C) : L.obj X ◁ ε R ≫ (swap X (𝟙_ D)).hom =
    (ρ_ _).hom ≫ (λ_ _).inv ≫ ε R ▷ L.obj X

namespace PairInterchange
variable (s : PairInterchange L R)

def leftInc (R : D ⥤ P) [R.Monoidal] (X : P) : X ≅ R.obj (𝟙_ D) ⊗ X :=
  (λ_ X).symm ≪≫ whiskerRightIso (εIso R) X

def rightInc (L : C ⥤ P) [L.Monoidal] (Y : P) : Y ≅ Y ⊗ L.obj (𝟙_ C) :=
  (ρ_ Y).symm ≪≫ whiskerLeftIso Y (εIso L)

/-- The tensorator for the ordered product. -/
def join (a b : C × D) :
    (R.obj a.2 ⊗ L.obj a.1) ⊗ R.obj b.2 ⊗ L.obj b.1 ⟶
      R.obj (a.2 ⊗ b.2) ⊗ L.obj (a.1 ⊗ b.1) :=
  interchangeMap _ _ (s.swap a.1 b.2) ≫ (μ R _ _ ⊗ₘ μ L _ _)

theorem left_join (X Z : C) :
    ((leftInc R (L.obj X)).hom ⊗ₘ (leftInc R (L.obj Z)).hom) ≫
      s.join (X, 𝟙_ D) (Z, 𝟙_ D) ≫ (R.map (λ_ (𝟙_ D)).hom ⊗ₘ L.map (𝟙 (X ⊗ Z))) =
      μ L X Z ≫ (leftInc R (L.obj (X ⊗ Z))).hom := by
  rw [join, assoc (interchangeMap _ _ _), tensorHom_comp_tensorHom]
  simp only [interchangeMap, leftInc, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, εIso_hom, L.map_id, comp_id, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ε R ▷ (L.obj X ⊗ L.obj Z) ⊗≫
        R.obj (𝟙_ D) ◁ (L.obj X ◁ ε R ≫ (s.swap X (𝟙_ D)).hom) ▷ L.obj Z ⊗≫
        ((μ R (𝟙_ D) (𝟙_ D) ≫ R.map (λ_ (𝟙_ D)).hom) ▷ (L.obj X ⊗ L.obj Z) ≫
          R.obj (𝟙_ D) ◁ μ L X Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ε R ▷ (L.obj X ⊗ L.obj Z) ⊗≫
        (R.obj (𝟙_ D) ◁ ε R ≫ μ R (𝟙_ D) (𝟙_ D) ≫ R.map (λ_ (𝟙_ D)).hom) ▷ (L.obj X ⊗ L.obj Z) ⊗≫
        R.obj (𝟙_ D) ◁ μ L X Z ⊗≫ 𝟙 _ := by rw [s.right_unit]; monoidal
    _ = 𝟙 _ ⊗≫ (ε R ▷ (L.obj X ⊗ L.obj Z) ≫ R.obj (𝟙_ D) ◁ μ L X Z) ⊗≫ 𝟙 _ := by
      rw [unitors_equal, ← Functor.LaxMonoidal.right_unitality]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem right_join (Y W : D) :
    ((rightInc L (R.obj Y)).hom ⊗ₘ (rightInc L (R.obj W)).hom) ≫
      s.join (𝟙_ C, Y) (𝟙_ C, W) ≫ (R.map (𝟙 (Y ⊗ W)) ⊗ₘ L.map (λ_ (𝟙_ C)).hom) =
      μ R Y W ≫ (rightInc L (R.obj (Y ⊗ W))).hom := by
  rw [join, assoc (interchangeMap _ _ _), tensorHom_comp_tensorHom]
  simp only [interchangeMap, rightInc, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, εIso_hom, R.map_id, comp_id, MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ (R.obj Y ⊗ R.obj W) ◁ ε L ⊗≫
        R.obj Y ◁ (ε L ▷ R.obj W ≫ (s.swap (𝟙_ C) W).hom) ▷ L.obj (𝟙_ C) ⊗≫
        ((R.obj Y ⊗ R.obj W) ◁ (μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom) ≫
          μ R Y W ▷ L.obj (𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (R.obj Y ⊗ R.obj W) ◁ ε L ⊗≫
        (R.obj Y ⊗ R.obj W) ◁ (ε L ▷ L.obj (𝟙_ C) ≫ μ L (𝟙_ C) (𝟙_ C) ≫ L.map (λ_ (𝟙_ C)).hom) ⊗≫
        μ R Y W ▷ L.obj (𝟙_ C) ⊗≫ 𝟙 _ := by rw [s.left_unit]; monoidal
    _ = 𝟙 _ ⊗≫ ((R.obj Y ⊗ R.obj W) ◁ ε L ≫ μ R Y W ▷ L.obj (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [← Functor.LaxMonoidal.left_unitality]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem ordered_join (X : C) (Y : D) :
    ((rightInc L (R.obj Y)).hom ⊗ₘ (leftInc R (L.obj X)).hom) ≫
      s.join (𝟙_ C, Y) (X, 𝟙_ D) ≫ (R.map (ρ_ Y).hom ⊗ₘ L.map (λ_ X).hom) =
      𝟙 (R.obj Y ⊗ L.obj X) := by
  rw [join, assoc (interchangeMap _ _ _), tensorHom_comp_tensorHom]
  simp only [interchangeMap, leftInc, rightInc, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, εIso_hom, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ R.obj Y ◁ ε L ▷ L.obj X ⊗≫
        R.obj Y ◁ (L.obj (𝟙_ C) ◁ ε R ≫ (s.swap (𝟙_ C) (𝟙_ D)).hom) ▷ L.obj X ⊗≫
        (μ R Y (𝟙_ D) ≫ R.map (ρ_ Y).hom) ▷ (L.obj (𝟙_ C) ⊗ L.obj X) ⊗≫
        R.obj Y ◁ (μ L (𝟙_ C) X ≫ L.map (λ_ X).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ R.obj Y ◁ (ε L ▷ L.obj X) ⊗≫
        (R.obj Y ◁ ε R ≫ μ R Y (𝟙_ D) ≫ R.map (ρ_ Y).hom) ▷ (L.obj (𝟙_ C) ⊗ L.obj X) ⊗≫
        R.obj Y ◁ (μ L (𝟙_ C) X ≫ L.map (λ_ X).hom) ⊗≫ 𝟙 _ := by rw [s.right_unit]; monoidal
    _ = 𝟙 _ ⊗≫ R.obj Y ◁ (ε L ▷ L.obj X ≫ μ L (𝟙_ C) X ≫ L.map (λ_ X).hom) ⊗≫ 𝟙 _ := by
      rw [← Functor.LaxMonoidal.right_unitality]; monoidal
    _ = _ := by rw [← Functor.LaxMonoidal.left_unitality]; monoidal

theorem reversed_join (X : C) (Y : D) :
    ((leftInc R (L.obj X)).hom ⊗ₘ (rightInc L (R.obj Y)).hom) ≫
      s.join (X, 𝟙_ D) (𝟙_ C, Y) ≫ (R.map (λ_ Y).hom ⊗ₘ L.map (ρ_ X).hom) =
      (s.swap X Y).hom := by
  rw [join, assoc (interchangeMap _ _ _), tensorHom_comp_tensorHom]
  simp only [interchangeMap, leftInc, rightInc, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, εIso_hom, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ε R ▷ (L.obj X ⊗ R.obj Y) ⊗≫
        R.obj (𝟙_ D) ◁ ((L.obj X ⊗ R.obj Y) ◁ ε L ≫ (s.swap X Y).hom ▷ L.obj (𝟙_ C)) ⊗≫
        (μ R (𝟙_ D) Y ≫ R.map (λ_ Y).hom) ▷ (L.obj X ⊗ L.obj (𝟙_ C)) ⊗≫
        R.obj Y ◁ (μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (ε R ▷ (L.obj X ⊗ R.obj Y) ≫ R.obj (𝟙_ D) ◁ (s.swap X Y).hom) ⊗≫
        (R.obj (𝟙_ D) ⊗ R.obj Y ⊗ L.obj X) ◁ ε L ⊗≫
        (μ R (𝟙_ D) Y ≫ R.map (λ_ Y).hom) ▷ (L.obj X ⊗ L.obj (𝟙_ C)) ⊗≫
        R.obj Y ◁ (μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (s.swap X Y).hom ⊗≫
        ((ε R ▷ (R.obj Y ⊗ L.obj X)) ▷ (𝟙_ P) ≫ (R.obj (𝟙_ D) ⊗ R.obj Y ⊗ L.obj X) ◁ ε L) ⊗≫
        (μ R (𝟙_ D) Y ≫ R.map (λ_ Y).hom) ▷ (L.obj X ⊗ L.obj (𝟙_ C)) ⊗≫
        R.obj Y ◁ (μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ⊗≫ 𝟙 _ := by rw [← whisker_exchange (ε R) (s.swap X Y).hom]; monoidal
    _ = 𝟙 _ ⊗≫ (s.swap X Y).hom ⊗≫
        (R.obj Y ⊗ L.obj X) ◁ ε L ⊗≫
        (ε R ▷ R.obj Y ≫ μ R (𝟙_ D) Y ≫ R.map (λ_ Y).hom) ▷ (L.obj X ⊗ L.obj (𝟙_ C)) ⊗≫
        R.obj Y ◁ (μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (ε R ▷ (R.obj Y ⊗ L.obj X)) (ε L)]; monoidal
    _ = 𝟙 _ ⊗≫ (s.swap X Y).hom ⊗≫ R.obj Y ◁
        (L.obj X ◁ ε L ≫ μ L X (𝟙_ C) ≫ L.map (ρ_ X).hom) ⊗≫ 𝟙 _ := by
      rw [← Functor.LaxMonoidal.left_unitality]; monoidal
    _ = _ := by rw [← Functor.LaxMonoidal.right_unitality]; monoidal

end PairInterchange
end CatLib
