/-
CatLib adaptation
Authors: Ce Shen
Created: 2026-12-10 00:19:22 +08:00
-/
/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Descending a braiding along epimorphic tensorators

The cancellation proof of Mathlib's `BraidedCategory.ofFaithful` also works for
a faithful lax monoidal functor when its tensorators and their whiskerings are epi.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Category

section Crossings
open Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.Faithful]
  [∀ X Y, Epi (μ F X Y)]

/-- A half-braiding `b` on `F X` descends naturally across epimorphic tensorators. -/
theorem descendedHalfBraiding_natural (X : C) (b : HalfBraiding (F.obj X)) (c : ∀ T, X ⊗ T ⟶ T ⊗ X)
    (w : ∀ T, μ F X T ≫ F.map (c T) = (b.β (F.obj T)).hom ≫ μ F T X) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ c Z = c Y ≫ f ▷ X := by
  apply F.map_injective
  apply (cancel_epi (μ F X Y)).mp
  rw [Functor.map_comp, ← μ_natural_right_assoc, w, Functor.map_comp,
    reassoc_of% w, b.naturality_assoc, μ_natural_left]

/-- If `q_{X,T} ≫ F(c_T) = b_{FT} ≫ q_{T,X}`, the hexagon of `b` implies the hexagon of `c`. -/
theorem descendedHalfBraiding_hexagon [∀ X Y Z, Epi (μ F X Y ▷ F.obj Z)] (X : C)
    (b : HalfBraiding (F.obj X)) (c : ∀ T, X ⊗ T ⟶ T ⊗ X)
    (w : ∀ T, μ F X T ≫ F.map (c T) = (b.β (F.obj T)).hom ≫ μ F T X) (Y Z : C) :
    (α_ X Y Z).hom ≫ c (Y ⊗ Z) ≫ (α_ Y Z X).hom = c Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c Z := by
  apply F.map_injective
  apply (cancel_epi (μ F (X ⊗ Y) Z)).mp
  apply (cancel_epi (μ F X Y ▷ F.obj Z)).mp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ←
    μ_natural_left_assoc, ← comp_whiskerRight_assoc, w, comp_whiskerRight_assoc,
    Functor.LaxMonoidal.associativity_assoc, Functor.LaxMonoidal.associativity_assoc,
    ← μ_natural_right, ← whiskerLeft_comp_assoc, w, whiskerLeft_comp_assoc,
    reassoc_of% w, b.naturality_assoc, Functor.LaxMonoidal.associativity, b.monoidal]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- A map `t : X ⊗ Y → P` intertwines descended half-braidings if
`F(t) ∘ μ_{X,Y}` intertwines their tensor in the ambient center. -/
theorem descendedHalfBraiding_tensorMap [∀ X Y Z, Epi (μ F X Y ▷ F.obj Z)]
    (X Y P Z : C) (bx : HalfBraiding (F.obj X)) (by' : HalfBraiding (F.obj Y))
    (bp : HalfBraiding (F.obj P)) (x : X ⊗ Z ⟶ Z ⊗ X) (y : Y ⊗ Z ⟶ Z ⊗ Y)
    (p : P ⊗ Z ⟶ Z ⊗ P) (t : X ⊗ Y ⟶ P)
    (hx : μ F X Z ≫ F.map x = (bx.β (F.obj Z)).hom ≫ μ F Z X)
    (hy : μ F Y Z ≫ F.map y = (by'.β (F.obj Z)).hom ≫ μ F Z Y)
    (hp : μ F P Z ≫ F.map p = (bp.β (F.obj Z)).hom ≫ μ F Z P)
    (h : (μ F X Y ≫ F.map t) ▷ F.obj Z ≫ (bp.β (F.obj Z)).hom =
      (((⟨F.obj X, bx⟩ : Center D) ⊗ (⟨F.obj Y, by'⟩ : Center D) : Center D).2.β (F.obj Z)).hom ≫
      F.obj Z ◁ (μ F X Y ≫ F.map t)) :
    t ▷ Z ≫ p = ((α_ X Y Z).hom ≫ X ◁ y ≫ (α_ X Z Y).inv ≫ x ▷ Y ≫
      (α_ Z X Y).hom) ≫ Z ◁ t := by
  apply F.map_injective
  apply (cancel_epi (μ F (X ⊗ Y) Z)).mp
  apply (cancel_epi (μ F X Y ▷ F.obj Z)).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [← μ_natural_left_assoc, hp, ← comp_whiskerRight_assoc, reassoc_of% h]
  rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
    ← whiskerLeft_comp_assoc, hy, whiskerLeft_comp_assoc, Functor.LaxMonoidal.associativity_inv_assoc,
    ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hx, comp_whiskerRight_assoc,
    Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right]
  erw [Center.tensor_β]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  change (((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (by'.β (F.obj Z)).hom ≫
    (α_ _ _ _).inv ≫ (bx.β (F.obj Z)).hom ▷ F.obj Y ≫ (α_ _ _ _).hom) ≫
    F.obj Z ◁ (μ F X Y ≫ F.map t)) ≫ μ F Z P = _
  simp only [Category.assoc, whiskerLeft_comp]

variable [BraidedCategory D]

/-- A crossing detected by a faithful lax monoidal functor is natural in the moving strand. -/
theorem descendedCrossing_natural (X : C) (c : ∀ T, X ⊗ T ⟶ T ⊗ X)
    (w : ∀ T, μ F X T ≫ F.map (c T) = (β_ _ _).hom ≫ μ F T X) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ c Z = c Y ≫ f ▷ X :=
  descendedHalfBraiding_natural F X (Center.ofBraidedObj (F.obj X)).2 c w f

/-- The forward hexagon descends for a single crossing induced by the ambient braiding. -/
theorem descendedCrossing_hexagon [∀ X Y Z, Epi (μ F X Y ▷ F.obj Z)] (X : C) (c : ∀ T, X ⊗ T ⟶ T ⊗ X)
    (w : ∀ T, μ F X T ≫ F.map (c T) = (β_ _ _).hom ≫ μ F T X) (Y Z : C) :
    (α_ X Y Z).hom ≫ c (Y ⊗ Z) ≫ (α_ Y Z X).hom = c Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c Z :=
  descendedHalfBraiding_hexagon F X (Center.ofBraidedObj (F.obj X)).2 c w Y Z

/-- The reverse hexagon identifies the half-braiding of a tensor product when
the three crossings have the same descent property on ambient tensors. -/
theorem descendedCrossing_tensor [∀ X Y Z, Epi (F.obj X ◁ μ F Y Z)] (X Y Z : C) (x : X ⊗ Z ⟶ Z ⊗ X) (y : Y ⊗ Z ⟶ Z ⊗ Y)
    (xy : (X ⊗ Y) ⊗ Z ⟶ Z ⊗ (X ⊗ Y))
    (hx : μ F X Z ≫ F.map x = (β_ _ _).hom ≫ μ F Z X)
    (hy : μ F Y Z ≫ F.map y = (β_ _ _).hom ≫ μ F Z Y)
    (hxy : μ F (X ⊗ Y) Z ≫ F.map xy = (β_ _ _).hom ≫ μ F Z (X ⊗ Y)) :
    (α_ X Y Z).inv ≫ xy ≫ (α_ Z X Y).inv = X ◁ y ≫ (α_ X Z Y).inv ≫ x ▷ Y := by
  apply F.map_injective
  apply (cancel_epi (μ F X (Y ⊗ Z))).mp
  apply (cancel_epi (F.obj X ◁ μ F Y Z)).mp
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ←
    μ_natural_right_assoc, ← whiskerLeft_comp_assoc, hy, whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.associativity_inv_assoc, Functor.LaxMonoidal.associativity_inv_assoc,
    ← μ_natural_left, ← comp_whiskerRight_assoc, hx, comp_whiskerRight_assoc, reassoc_of% hxy,
    braiding_naturality_left_assoc, Functor.LaxMonoidal.associativity_inv, hexagon_reverse_assoc]
end Crossings

/-- A family of crossings descends to a braiding if `F(c̄) ∘ μ = μ ∘ c` and
the tensorators are epimorphisms even after whiskering with an image object. -/
@[instance_reducible]
def braidingOfEpiTensorators {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.Faithful] [∀ X Y, Epi (μ F X Y)]
    [∀ X Y Z, Epi (μ F X Y ▷ F.obj Z)] [∀ X Y Z, Epi (F.obj X ◁ μ F Y Z)]
    (β : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X)
    (w : ∀ X Y, μ F X Y ≫ F.map (β X Y).hom = (β_ _ _).hom ≫ μ F Y X) :
    BraidedCategory C where
  braiding := β
  braiding_naturality_left := by
    intro X Y f Z
    apply F.map_injective
    refine (cancel_epi (μ F X Z)).1 ?_
    rw [Functor.map_comp, ← μ_natural_left_assoc, w, Functor.map_comp,
      reassoc_of% w, braiding_naturality_left_assoc, μ_natural_right]
  braiding_naturality_right X _ _ f :=
    descendedCrossing_natural F X (fun T => (β X T).hom) (w X) f
  hexagon_forward X Y Z :=
    descendedCrossing_hexagon F X (fun T => (β X T).hom) (w X) Y Z
  hexagon_reverse X Y Z :=
    descendedCrossing_tensor F X Y Z _ _ _ (w X Z) (w Y Z) (w (X ⊗ Y) Z)

end CatLib
