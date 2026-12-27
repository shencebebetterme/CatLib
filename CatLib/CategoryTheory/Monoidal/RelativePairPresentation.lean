/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:50:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativePairCrossing

/-! # Transport of relative crossings along a presentation on pairs

The comparison need not be a definitional equality. This allows one to
work with a monoidal functor obtained by descent from the product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open RelativeHalfBraiding Category
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
variable {C D P : Type*} [Category* C] [Category* D] [Category* P]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P]
  {L : C ⥤ P} {R : D ⥤ P} [L.Monoidal] [R.Monoidal]
  {Z W : P}

namespace CrossingSquare

variable {A B : P} {a : Z ⊗ A ≅ A ⊗ Z} {b : Z ⊗ B ≅ B ⊗ Z} {c : W ⊗ A ≅ A ⊗ W}
    {d : W ⊗ B ≅ B ⊗ W} {e : A ≅ B}

theorem move_comm (h : CrossingSquare a b e.hom) (j : CrossingSquare c d e.hom)
    (f : Z ⟶ W) (u : f ▷ A ≫ c.hom = a.hom ≫ A ◁ f) :
    f ▷ B ≫ d.hom = b.hom ≫ B ◁ f := by
  unfold CrossingSquare at h j
  apply (cancel_epi (Z ◁ e.hom)).mp
  rw [← assoc, whisker_exchange, assoc, j, ← assoc, u, assoc,
    whisker_exchange, ← assoc, ← h, assoc]

theorem tensor_comm (f : Z ⟶ W)
    (u : f ▷ A ≫ c.hom = a.hom ≫ A ◁ f) (v : f ▷ B ≫ d.hom = b.hom ≫ B ◁ f) :
    f ▷ (A ⊗ B) ≫ (crossTests c d).hom = (crossTests a b).hom ≫ (A ⊗ B) ◁ f := by
  dsimp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ A ≫ c.hom) ▷ B ⊗≫ A ◁ d.hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ a.hom ▷ B ⊗≫ A ◁ (f ▷ B ≫ d.hom) ⊗≫ 𝟙 _ := by rw [u]; monoidal
    _ = _ := by rw [v]; monoidal

end CrossingSquare

namespace PairInterchange
variable {s : PairInterchange L R}

/-- A specified monoidal functor presents the ordered tensor products. -/
structure Presentation (s : PairInterchange L R) (F : C × D ⥤ P) [F.Monoidal] where
  iso (U : C × D) : F.obj U ≅ R.obj U.2 ⊗ L.obj U.1
  naturality {U V : C × D} (f : U ⟶ V) :
    F.map f ≫ (iso V).hom = (iso U).hom ≫ (R.map f.2 ⊗ₘ L.map f.1)
  tensor (U V : C × D) :
    μ F U V ≫ (iso (U ⊗ V)).hom = ((iso U).hom ⊗ₘ (iso V).hom) ≫ s.join U V

namespace Presentation
variable {F : C × D ⥤ P} [F.Monoidal] (p : s.Presentation F)

/-- Express the given crossing in the ordered coordinates. -/
def split (a : RelativeHalfBraiding F Z) : s.Crossing Z where
  β U := CrossingSquare.transport (a.β U) (p.iso U)
  naturality {U V} f := by
    have h := (CrossingSquare.transport_hom (a.β U) (p.iso U)).symm.comp
      ((show CrossingSquare _ _ _ from a.naturality f).comp
        (CrossingSquare.transport_hom (a.β V) (p.iso V)))
    rw [p.naturality, Iso.inv_hom_id_assoc] at h
    exact h
  tensor U V := by
    have h := ((CrossingSquare.transport_hom (a.β U) (p.iso U)).symm.tensor
      (CrossingSquare.transport_hom (a.β V) (p.iso V)).symm).comp
      ((a.cross_μ U V).comp (CrossingSquare.transport_hom (a.β _) (p.iso _)))
    rw [p.tensor, ← assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom,
      whiskerLeft_id, id_comp] at h
    exact h

theorem split_square (a : RelativeHalfBraiding F Z) (U : C × D) :
    CrossingSquare (a.β U) ((p.split a).β U) (p.iso U).hom :=
  CrossingSquare.transport_hom (a.β U) (p.iso U)

/-- Assemble a crossing with the presented functor. -/
def merge (a : s.Crossing Z) : RelativeHalfBraiding F Z where
  β U := CrossingSquare.transport (a.β U) (p.iso U).symm
  naturality {U V} f := by
    have h := (CrossingSquare.transport_hom (a.β U) (p.iso U).symm).symm.comp
      ((a.naturality f).comp (CrossingSquare.transport_hom (a.β V) (p.iso V).symm))
    rw [Iso.symm_inv, Iso.symm_hom, ← assoc, ← p.naturality,
      assoc, Iso.hom_inv_id, comp_id] at h
    exact h
  monoidal U V := by
    have h := ((CrossingSquare.transport_hom (a.β U) (p.iso U).symm).symm.tensor
      (CrossingSquare.transport_hom (a.β V) (p.iso V).symm).symm).comp
      ((a.tensor U V).comp (CrossingSquare.transport_hom (a.β _) (p.iso _).symm))
    rw [Iso.symm_inv, Iso.symm_inv, Iso.symm_hom, ← assoc, ← p.tensor, assoc,
      Iso.hom_inv_id, comp_id] at h
    simpa only [CrossingSquare, crossTests, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, μIso_hom, assoc] using h

theorem split_merge (a : s.Crossing Z) : p.split (p.merge a) = a := by
  have eq (U : C × D) : (p.split (p.merge a)).β U = a.β U :=
    CrossingSquare.unique (e := p.iso U) (p.split_square (p.merge a) U)
      (CrossingSquare.transport_hom (a.β U) (p.iso U).symm).symm
  have ext (x y : s.Crossing Z) (e : x.β = y.β) : x = y := by
    cases x; cases y; cases e; rfl
  exact ext _ _ (funext eq)

theorem comm_iff (a : RelativeHalfBraiding F Z) (b : RelativeHalfBraiding F W) (f : Z ⟶ W) :
    (∀ U, f ▷ F.obj U ≫ (b.β U).hom = (a.β U).hom ≫ F.obj U ◁ f) ↔
    (∀ X, f ▷ L.obj X ≫ ((p.split b).l X).hom = ((p.split a).l X).hom ≫ L.obj X ◁ f) ∧
    (∀ Y, f ▷ R.obj Y ≫ ((p.split b).r Y).hom = ((p.split a).r Y).hom ≫ R.obj Y ◁ f) := by
  constructor
  · intro h
    have t (U) := (p.split_square a U).move_comm (p.split_square b U) f (h U)
    exact ⟨fun X => CrossingSquare.move_comm (e := (leftInc R (L.obj X)).symm)
        ((p.split a).left_inc X).symm ((p.split b).left_inc X).symm f (t (X,𝟙_ D)),
      fun Y => CrossingSquare.move_comm (e := (rightInc L (R.obj Y)).symm)
        ((p.split a).right_inc Y).symm ((p.split b).right_inc Y).symm f (t (𝟙_ C,Y))⟩
  · rintro ⟨h, g⟩ ⟨X,Y⟩
    apply CrossingSquare.move_comm (e := (p.iso (X,Y)).symm)
      (p.split_square a _).symm (p.split_square b _).symm
    rw [(p.split a).ordered, (p.split b).ordered]
    exact CrossingSquare.tensor_comm f (g Y) (h X)

theorem left_square (a : RelativeHalfBraiding F Z) (X : C) :
    CrossingSquare (a.β (X, 𝟙_ D)) ((p.split a).l X)
      ((p.iso (X, 𝟙_ D)).hom ≫ (leftInc R (L.obj X)).inv) :=
  (p.split_square a _).comp ((p.split a).left_inc X).symm

theorem right_square (a : RelativeHalfBraiding F Z) (Y : D) :
    CrossingSquare (a.β (𝟙_ C, Y)) ((p.split a).r Y)
      ((p.iso (𝟙_ C, Y)).hom ≫ (rightInc L (R.obj Y)).inv) :=
  (p.split_square a _).comp ((p.split a).right_inc Y).symm

theorem left_tensor (a : RelativeHalfBraiding F Z) (b : RelativeHalfBraiding F W) (X : C) :
    (p.split (a.tensor b)).l X = crossProduct ((p.split a).l X) ((p.split b).l X) :=
  CrossingSquare.unique (e := p.iso (X, 𝟙_ D) ≪≫ (leftInc R (L.obj X)).symm)
    (p.left_square _ X) (crossProduct_natural _ (p.left_square a X) (p.left_square b X))

theorem right_tensor (a : RelativeHalfBraiding F Z) (b : RelativeHalfBraiding F W) (Y : D) :
    (p.split (a.tensor b)).r Y = crossProduct ((p.split a).r Y) ((p.split b).r Y) :=
  CrossingSquare.unique (e := p.iso (𝟙_ C, Y) ≪≫ (rightInc L (R.obj Y)).symm)
    (p.right_square _ Y) (crossProduct_natural _ (p.right_square a Y) (p.right_square b Y))

theorem left_unit :
    ∀ X : C, (p.split (𝟙_ (RelativeCenter F)).2).l X = (𝟙_ (RelativeCenter L)).2.β X :=
  fun X => CrossingSquare.unique (e := p.iso (X, 𝟙_ D) ≪≫ (leftInc R (L.obj X)).symm)
    (p.left_square _ X) ((𝟙_ (Center P)).2.naturality _)

theorem right_unit :
    ∀ Y : D, (p.split (𝟙_ (RelativeCenter F)).2).r Y = (𝟙_ (RelativeCenter R)).2.β Y :=
  fun Y => CrossingSquare.unique (e := p.iso (𝟙_ C, Y) ≪≫ (rightInc L (R.obj Y)).symm)
    (p.right_square _ Y) ((𝟙_ (Center P)).2.naturality _)

end Presentation
end PairInterchange

/-- Restrict the test objects of a relative half-braiding along a monoidal functor. -/
def RelativeHalfBraiding.precompose (J : D ⥤ C) [J.Monoidal] (a : RelativeHalfBraiding L Z) :
    RelativeHalfBraiding (J ⋙ L) Z where
  β X := a.β (J.obj X)
  naturality f := a.naturality (J.map f)
  monoidal X Y := by
    have t := (a.cross_μ (J.obj X) (J.obj Y)).comp
      (show CrossingSquare _ _ _ from a.naturality (μ J X Y))
    simpa only [CrossingSquare, crossTests, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, μIso_hom, assoc, Functor.comp_obj,
      Functor.LaxMonoidal.comp_μ] using t

end CatLib
