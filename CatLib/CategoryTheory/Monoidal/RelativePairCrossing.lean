/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:48:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePair

/-! # Crossings with the two factors of an ordered product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open RelativeHalfBraiding Category
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
  {L : C ⥤ P} {R : D ⥤ P} [L.Monoidal] [R.Monoidal]
  {Z : P}

theorem RelativeHalfBraiding.cross_μ (a : RelativeHalfBraiding L Z) (X X' : C) :
    CrossingSquare (crossTests (a.β X) (a.β X')) (a.β (X ⊗ X')) (μ L X X') := by
  simpa only [CrossingSquare, crossTests, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, μIso_hom, assoc] using a.monoidal X X'

theorem RelativeHalfBraiding.cross_ε (a : RelativeHalfBraiding L Z) :
    CrossingSquare (ρ_ Z ≪≫ (λ_ Z).symm) (a.β (𝟙_ C)) (ε L) := by
  let X := 𝟙_ C
  let : (tensorRight (L.obj X)).Faithful := Functor.Faithful.of_iso
    ((rightUnitorNatIso P).symm ≪≫ (tensoringRight P).mapIso (εIso L))
  let u := CrossingSquare.transport (a.β X) (εIso L).symm
  have hu : CrossingSquare u (a.β X) (ε L) :=
    (CrossingSquare.transport_hom (a.β X) (εIso L).symm).symm
  have e := (hu.tensor (CrossingSquare.refl (a.β X))).comp
    ((a.cross_μ X X).comp (show CrossingSquare _ (a.β X) (L.map (λ_ X).hom)
      from a.naturality (λ_ X).hom))
  rw [tensorHom_id, ← Functor.LaxMonoidal.left_unitality] at e
  have d : u = ρ_ Z ≪≫ (λ_ Z).symm := CrossingSquare.crossTests_injective (a.β X)
    (CrossingSquare.unique (e := (λ_ (L.obj X)).symm) e.symm (CrossingSquare.left_unit (a.β X)).symm)
  exact d ▸ hu

theorem CrossingSquare.right_unit {Y : P} (s : Z ⊗ Y ≅ Y ⊗ Z) :
    CrossingSquare (crossTests s (ρ_ Z ≪≫ (λ_ Z).symm)) s (ρ_ Y).hom := by
  unfold CrossingSquare
  dsimp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  monoidal

namespace PairInterchange

/-- Relative crossings written on the ordered tensor products. -/
structure Crossing (s : PairInterchange L R) (Z : P) where
  β (a : C × D) : Z ⊗ (R.obj a.2 ⊗ L.obj a.1) ≅ (R.obj a.2 ⊗ L.obj a.1) ⊗ Z
  naturality {a b : C × D} (f : a ⟶ b) :
    CrossingSquare (β a) (β b) (R.map f.2 ⊗ₘ L.map f.1)
  tensor (a b : C × D) : CrossingSquare (crossTests (β a) (β b)) (β (a ⊗ b)) (s.join a b)

namespace Crossing
variable {s : PairInterchange L R} (d : s.Crossing Z)

def l (X : C) := CrossingSquare.transport (d.β (X, 𝟙_ D)) (leftInc R (L.obj X)).symm

def r (Y : D) := CrossingSquare.transport (d.β (𝟙_ C, Y)) (rightInc L (R.obj Y)).symm

theorem left_inc (X : C) : CrossingSquare (d.l X) (d.β (X, 𝟙_ D)) (leftInc R (L.obj X)).hom :=
  (CrossingSquare.transport_hom (d.β (X, 𝟙_ D)) (leftInc R (L.obj X)).symm).symm

theorem right_inc (Y : D) : CrossingSquare (d.r Y) (d.β (𝟙_ C, Y)) (rightInc L (R.obj Y)).hom :=
  (CrossingSquare.transport_hom (d.β (𝟙_ C, Y)) (rightInc L (R.obj Y)).symm).symm

theorem left_tensor (X W : C) : CrossingSquare (crossTests (d.l X) (d.l W)) (d.l (X ⊗ W)) (μ L X W) := by
  let f : (X, 𝟙_ D) ⊗ (W, 𝟙_ D) ⟶ (X ⊗ W, 𝟙_ D) :=
    Prod.mkHom (𝟙 _) (λ_ _).hom
  have e := ((d.left_inc X).tensor (d.left_inc W)).comp
    ((d.tensor _ _).comp (d.naturality f))
  dsimp only [f, Prod.mkHom] at e
  rw [s.left_join] at e
  simpa only [assoc, Iso.hom_inv_id, comp_id] using e.comp (d.left_inc _).symm

theorem right_tensor (Y V : D) : CrossingSquare (crossTests (d.r Y) (d.r V)) (d.r (Y ⊗ V)) (μ R Y V) := by
  let f : (𝟙_ C, Y) ⊗ (𝟙_ C, V) ⟶ (𝟙_ C, Y ⊗ V) :=
    Prod.mkHom (λ_ _).hom (𝟙 _)
  have e := ((d.right_inc Y).tensor (d.right_inc V)).comp
    ((d.tensor _ _).comp (d.naturality f))
  dsimp only [f, Prod.mkHom] at e
  rw [s.right_join] at e
  simpa only [assoc, Iso.hom_inv_id, comp_id] using e.comp (d.right_inc _).symm

/-- The crossing with each ordered pair is forced by the two restrictions. -/
theorem ordered (X : C) (Y : D) : d.β (X, Y) = crossTests (d.r Y) (d.l X) := by
  let f : (𝟙_ C, Y) ⊗ (X, 𝟙_ D) ⟶ (X, Y) :=
    Prod.mkHom (λ_ _).hom (ρ_ _).hom
  have e := ((d.right_inc Y).tensor (d.left_inc X)).comp
    ((d.tensor _ _).comp (d.naturality f))
  dsimp only [f, Prod.mkHom] at e
  rw [s.ordered_join] at e
  exact CrossingSquare.unique (e := Iso.refl _) e (CrossingSquare.refl _)

/-- The opposite order recovers the mixed diagram. -/
theorem swap (X : C) (Y : D) :
    CrossingSquare (crossTests (d.l X) (d.r Y)) (crossTests (d.r Y) (d.l X)) (s.swap X Y).hom := by
  let f : (X, 𝟙_ D) ⊗ (𝟙_ C, Y) ⟶ (X, Y) := Prod.mkHom (ρ_ _).hom (λ_ _).hom
  have e := ((d.left_inc X).tensor (d.right_inc Y)).comp
    ((d.tensor _ _).comp (d.naturality f))
  dsimp only [f, Prod.mkHom] at e
  rw [s.reversed_join, d.ordered] at e
  exact e

/-- The relative half-braiding on the first factor. -/
def left : RelativeHalfBraiding L Z where
  β := d.l
  naturality {X W} f := by
    have a := (d.left_inc X).comp
      ((d.naturality (Prod.mkHom f (𝟙 (𝟙_ D)))).comp (d.left_inc W).symm)
    have e : (leftInc R (L.obj X)).hom ≫ (R.map (𝟙 _) ⊗ₘ L.map f) ≫ (leftInc R (L.obj W)).inv =
        L.map f := by
      rw [← assoc, Iso.comp_inv_eq, R.map_id, id_tensorHom]
      simp only [leftInc, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, εIso_hom, assoc]
      rw [← whisker_exchange, ← assoc, ← leftUnitor_inv_naturality, assoc]
    exact (show CrossingSquare (d.l X) (d.l W) (L.map f) from e ▸ a)
  monoidal X W := by
    simpa only [CrossingSquare, crossTests, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, μIso_hom, assoc] using d.left_tensor X W

/-- The relative half-braiding on the second factor. -/
def right : RelativeHalfBraiding R Z where
  β := d.r
  naturality {Y V} g := by
    have a := (d.right_inc Y).comp
      ((d.naturality (Prod.mkHom (𝟙 (𝟙_ C)) g)).comp (d.right_inc V).symm)
    have e : (rightInc L (R.obj Y)).hom ≫ (R.map g ⊗ₘ L.map (𝟙 _)) ≫ (rightInc L (R.obj V)).inv =
        R.map g := by
      rw [← assoc, Iso.comp_inv_eq, L.map_id, tensorHom_id]
      simp only [rightInc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, εIso_hom, assoc]
      rw [whisker_exchange, ← assoc, ← rightUnitor_inv_naturality, assoc]
    exact (show CrossingSquare (d.r Y) (d.r V) (R.map g) from e ▸ a)
  monoidal Y V := by
    simpa only [CrossingSquare, crossTests, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, μIso_hom, assoc] using d.right_tensor Y V

variable (s) (a : RelativeHalfBraiding L Z) (b : RelativeHalfBraiding R Z)
    (h : ∀ X Y, CrossingSquare (crossTests (a.β X) (b.β Y))
      (crossTests (b.β Y) (a.β X)) (s.swap X Y).hom)

/-- Commute with the right factor and then the left factor. -/
def ofFactors : s.Crossing Z where
  β U := crossTests (b.β U.2) (a.β U.1)
  naturality f := CrossingSquare.tensor (b.naturality f.2) (a.naturality f.1)
  tensor U V := (CrossingSquare.interchangeMap _ _ _ _ (h U.1 V.2)).comp
    ((b.cross_μ _ _).tensor (a.cross_μ _ _))

theorem ofFactors_left (X : C) : (ofFactors s a b h).l X = a.β X := by
  apply CrossingSquare.unique (e := (leftInc R (L.obj X)).symm)
    ((ofFactors s a b h).left_inc X).symm
  apply CrossingSquare.symm (e := leftInc R (L.obj X))
  have t := (CrossingSquare.left_unit (a.β X)).symm.comp
    (b.cross_ε.tensor (CrossingSquare.refl (a.β X)))
  rw [tensorHom_id] at t
  exact t

theorem ofFactors_right (Y : D) : (ofFactors s a b h).r Y = b.β Y := by
  apply CrossingSquare.unique (e := (rightInc L (R.obj Y)).symm)
    ((ofFactors s a b h).right_inc Y).symm
  apply CrossingSquare.symm (e := rightInc L (R.obj Y))
  have t := (CrossingSquare.right_unit (b.β Y)).symm.comp
    ((CrossingSquare.refl (b.β Y)).tensor a.cross_ε)
  rw [id_tensorHom] at t
  exact t

end Crossing
end PairInterchange
end CatLib
