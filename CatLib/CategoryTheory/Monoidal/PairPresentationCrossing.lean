/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:43:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PairPresentationSections
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Monoidal.HalfBraiding

/-! # The four crossings of a monoidal pair

Along the same section the crossing is transported by the monoidal
comparison. Along opposite sections it is given by the interchange and
its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open RelativeHalfBraiding
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section
variable {C P S : Type*} [Category* C] [Category* P] [Category* S]
    [MonoidalCategory C] [MonoidalCategory P] [MonoidalCategory S]
    {L : C ⥤ P} {G : C ⥤ S} {F : S ⥤ P} [L.Monoidal] [G.Monoidal] [F.Monoidal]

/-- A monoidal comparison transports specified crossings, with no ambient
braiding assumption on any of the categories. -/
theorem RelativeHalfBraiding.mapCrossing_compare
    (e : L ≅ G ⋙ F) [e.hom.IsMonoidal] {X Y : C} (c : X ⊗ Y ≅ Y ⊗ X)
    (d : G.obj X ⊗ G.obj Y ≅ G.obj Y ⊗ G.obj X)
    (h : μ G X Y ≫ G.map c.hom = d.hom ≫ μ G Y X) :
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ (mapCrossing F d).hom =
      (mapCrossing L c).hom ≫ (e.hom.app Y ⊗ₘ e.hom.app X) := by
  apply (cancel_mono (μ (G ⋙ F) Y X)).mp
  rw [assoc, assoc, ← NatTrans.IsMonoidal.tensor (τ := e.hom), mapCrossing_hom,
    mapCrossing_hom, assoc, assoc, assoc, assoc, Functor.Monoidal.δ_μ_assoc,
    e.hom.naturality]
  simp only [comp_μ, Functor.comp_map, Functor.Monoidal.δ_μ_assoc]
  rw [← F.map_comp, ← h, F.map_comp]
  simpa only [comp_μ, assoc] using
    ((reassoc_of% NatTrans.IsMonoidal.tensor (τ := e.hom) X Y) (F.map (G.map c.hom))).symm

end

namespace PairInterchange.Presentation
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
    {L : C ⥤ P} {R : D ⥤ P} [L.Monoidal] [R.Monoidal]
    {F : C × D ⥤ P} [F.Monoidal] {s : PairInterchange L R}
    (p : s.Presentation F)
local notation "I₁" => (𝟙_ (Center C))
local notation "I₂" => (𝟙_ (Center D))

theorem left_left (Z : Center C) (X : C) :
    (p.leftIso.hom.app Z.1 ⊗ₘ p.leftIso.hom.app X) ≫
      (mapCrossing F ((Z.2.β X).prod (I₂.2.β (𝟙_ D)))).hom =
    (mapCrossing L (Z.2.β X)).hom ≫ (p.leftIso.hom.app X ⊗ₘ p.leftIso.hom.app Z.1) := by
  apply mapCrossing_compare p.leftIso
  apply Prod.ext
  · exact (id_comp _).trans (comp_id _).symm
  · change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = (I₂.2.β (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    erw [HalfBraiding.β_unit_hom, assoc, Iso.inv_hom_id, unitors_equal]
    rfl

theorem right_right (Z : Center D) (Y : D) :
    (p.rightIso.hom.app Z.1 ⊗ₘ p.rightIso.hom.app Y) ≫
      (mapCrossing F ((I₁.2.β (𝟙_ C)).prod (Z.2.β Y))).hom =
    (mapCrossing R (Z.2.β Y)).hom ≫ (p.rightIso.hom.app Y ⊗ₘ p.rightIso.hom.app Z.1) := by
  apply mapCrossing_compare p.rightIso
  apply Prod.ext
  · change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (I₁.2.β (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom
    erw [HalfBraiding.β_unit_hom, assoc, Iso.inv_hom_id, unitors_equal]
    rfl
  · exact (id_comp _).trans (comp_id _).symm

theorem left_right (Z : Center C) (Y : D) :
    (p.leftIso.hom.app Z.1 ⊗ₘ p.rightIso.hom.app Y) ≫
      (mapCrossing F ((Z.2.β (𝟙_ C)).prod (I₂.2.β Y))).hom =
    (s.swap Z.1 Y).hom ≫ (p.rightIso.hom.app Y ⊗ₘ p.leftIso.hom.app Z.1) := by
  let a := (λ_ Z.1).prod (ρ_ Y)
  apply (cancel_mono (μ F (𝟙_ C,Y) (Z.1,𝟙_ D) ≫ F.map a.hom)).mp
  rw [assoc, assoc, mapCrossing_hom, assoc, assoc]
  erw [Functor.Monoidal.δ_μ_assoc, ← F.map_comp]
  have w : ((Z.2.β (𝟙_ C)).prod (I₂.2.β Y)).hom ≫ a.hom =
      ((ρ_ Z.1).hom ×ₘ (λ_ Y).hom) := by
    apply Prod.ext
    · change (Z.2.β (𝟙_ C)).hom ≫ (λ_ Z.1).hom = _
      rw [HalfBraiding.β_unit_hom, assoc, Iso.inv_hom_id, comp_id]
    · change ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (ρ_ Y).hom = (λ_ Y).hom
      rw [assoc, Iso.inv_hom_id, comp_id]
  erw [w,p.reversed]
  exact (congrArg ((s.swap Z.1 Y).hom ≫ ·) (p.ordered Z.1 Y)).symm

theorem right_left (Z : Center D) (X : C) :
    (p.rightIso.hom.app Z.1 ⊗ₘ p.leftIso.hom.app X) ≫
      (mapCrossing F ((I₁.2.β X).prod (Z.2.β (𝟙_ D)))).hom =
    (s.swap X Z.1).inv ≫ (p.leftIso.hom.app X ⊗ₘ p.rightIso.hom.app Z.1) := by
  let a := (ρ_ X).prod (λ_ Z.1)
  apply (cancel_mono (μ F (X,𝟙_ D) (𝟙_ C,Z.1) ≫ F.map a.hom)).mp
  rw [assoc, assoc, mapCrossing_hom, assoc, assoc]
  erw [Functor.Monoidal.δ_μ_assoc, ← F.map_comp]
  have w : ((I₁.2.β X).prod (Z.2.β (𝟙_ D))).hom ≫ a.hom =
      ((λ_ X).hom ×ₘ (ρ_ Z.1).hom) := by
    apply Prod.ext
    · change ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom = (λ_ X).hom
      rw [assoc, Iso.inv_hom_id, comp_id]
    · change (Z.2.β (𝟙_ D)).hom ≫ (λ_ Z.1).hom = (ρ_ Z.1).hom
      rw [HalfBraiding.β_unit_hom, assoc, Iso.inv_hom_id, comp_id]
  change _ = (s.swap X Z.1).inv ≫ _ ≫ _ ≫ F.map ((ρ_ X).hom ×ₘ (λ_ Z.1).hom)
  erw [w,p.ordered,p.reversed,Iso.inv_hom_id_assoc]


end PairInterchange.Presentation

/-- If the test object has been replaced along an isomorphism, a commuting
square on both variables reduces to commutation in the moving object. -/
theorem CrossingSquare.pull_test {P : Type*} [Category* P] [MonoidalCategory P]
    {X Y Z W : P} {e : X ≅ Y} {f : Z ⟶ W}
    {a : Z ⊗ X ≅ X ⊗ Z} {b : W ⊗ Y ≅ Y ⊗ W} {c : W ⊗ X ≅ X ⊗ W}
    (h : CrossingSquare b c e.inv)
    (w : (f ⊗ₘ e.hom) ≫ b.hom = a.hom ≫ (e.hom ⊗ₘ f)) :
    f ▷ X ≫ c.hom = a.hom ≫ X ◁ f := by
  have k : CrossingSquare c b e.hom := CrossingSquare.symm (e := e.symm) h
  unfold CrossingSquare at k
  apply (cancel_mono (e.hom ▷ W)).mp
  rw [assoc, assoc, ← k, ← assoc, ← tensorHom_def, w, tensorHom_def']

end CatLib
