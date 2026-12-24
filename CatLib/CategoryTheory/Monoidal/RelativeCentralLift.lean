/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:29:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor

/-!
# The central lift of restriction to a relative Drinfeld center

Restricting along `F : D ⥤ C` lifts canonically to a braided tensor
functor from `Z(C)` into `Z(Z_F(C))`. The lifted exchange with a
relative central object is just the original half-braiding on its
underlying object. This is the centrality square in the construction
of Gelaki–Naidu–Nikshych, Lemma 3.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory RelativeHalfBraiding
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : D ⥤ C) [F.Monoidal]

/-- The original crossing intertwines the two relative half-braidings. -/
def centralIso (Z : Center C) (Y : RelativeCenter F) :
    (restrict F).obj Z ⊗ Y ≅ Y ⊗ (restrict F).obj Z :=
  isoMk (Z.2.β Y.1) (fun U => by
    change (Z.2.β Y.1).hom ▷ F.obj U ≫ (crossProduct (Y.2.β U) (Z.2.β (F.obj U))).hom =
      (crossProduct (Z.2.β (F.obj U)) (Y.2.β U)).hom ≫ F.obj U ◁ (Z.2.β Y.1).hom
    simp only [crossProduct, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, Category.assoc]
    rw [← IsIso.inv_comp_eq, IsIso.Iso.inv_hom, ← HalfBraiding.monoidal_assoc,
      ← HalfBraiding.naturality_assoc, HalfBraiding.monoidal]
    simp)

/-- Lift the ordinary center to the center of the relative center. -/
def centralLift : Center C ⥤ Center (RelativeCenter F) where
  obj Z := ⟨(restrict F).obj Z, {
    β Y := centralIso F Z Y
    naturality f := Hom.ext (Z.2.naturality f.f)
    monoidal X Y := Hom.ext (Z.2.monoidal X.1 Y.1) }⟩
  map f := ⟨(restrict F).map f, fun Y => Hom.ext (f.comm Y.1)⟩

instance : (centralLift F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left := fun f Y => by
      apply Center.ext
      change (restrict F).map f ▷ (restrict F).obj Y ≫ 𝟙 _ = 𝟙 _ ≫ (restrict F).map (f ▷ Y)
      rw [Category.comp_id, Category.id_comp]
      rfl
    μIso_hom_natural_right := fun X f => by
      apply Center.ext
      change (restrict F).obj X ◁ (restrict F).map f ≫ 𝟙 _ = 𝟙 _ ≫ (restrict F).map (X ◁ f)
      rw [Category.comp_id, Category.id_comp]
      rfl
    associativity := fun X Y Z => by
      apply Center.ext
      change 𝟙 _ ▷ (restrict F).obj Z ≫ 𝟙 _ ≫ (restrict F).map (α_ X Y Z).hom =
        (α_ ((restrict F).obj X) ((restrict F).obj Y) ((restrict F).obj Z)).hom ≫
          (restrict F).obj X ◁ 𝟙 _ ≫ 𝟙 _
      simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := fun X => by
      apply Center.ext
      change (λ_ ((restrict F).obj X)).hom =
        𝟙 _ ▷ (restrict F).obj X ≫ 𝟙 _ ≫ (restrict F).map (λ_ X).hom
      rw [id_whiskerRight, Category.id_comp, Category.id_comp]
      rfl
    right_unitality := fun X => by
      apply Center.ext
      change (ρ_ ((restrict F).obj X)).hom =
        (restrict F).obj X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (restrict F).map (ρ_ X).hom
      rw [whiskerLeft_id, Category.id_comp, Category.id_comp]
      rfl }

/-- Forgetting the second central structure recovers the original restriction. -/
theorem centralLift_forget : centralLift F ⋙ Center.forget (RelativeCenter F) = restrict F := rfl

instance : (centralLift F).Braided where
  braided Z W := by
    change 𝟙 _ ≫ (centralLift F).map (β_ Z W).hom =
      (β_ ((centralLift F).obj Z) ((centralLift F).obj W)).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- The right-to-left convention for the central strand. -/
def exchange (X : RelativeCenter F) (Z : Center C) :
    X ⊗ (restrict F).obj Z ≅ (restrict F).obj Z ⊗ X :=
  (centralIso F Z X).symm

@[reassoc] theorem exchange_natural {X Y : RelativeCenter F} (f : X ⟶ Y) (Z : Center C) :
    f ▷ (restrict F).obj Z ≫ (exchange F Y Z).hom =
      (exchange F X Z).hom ≫ (restrict F).obj Z ◁ f := by
  apply (cancel_epi (centralIso F Z X).hom).mp
  change _ = _ ≫ (centralIso F Z X).inv ≫ _
  have h : (restrict F).obj Z ◁ f ≫ (centralIso F Z Y).hom = (centralIso F Z X).hom ≫ f ▷ _ :=
    Hom.ext (Z.2.naturality f.f)
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]
  rw [show (exchange F Y Z).hom = (centralIso F Z Y).inv from rfl, Iso.hom_inv_id, Category.comp_id]

theorem exchange_forward (X : RelativeCenter F) (Y Z : Center C) :
    (α_ X ((restrict F).obj Y) ((restrict F).obj Z)).hom ≫ (exchange F X (Y ⊗ Z)).hom ≫
      (α_ ((restrict F).obj Y) ((restrict F).obj Z) X).hom =
    (exchange F X Y).hom ▷ (restrict F).obj Z ≫
      (α_ ((restrict F).obj Y) X ((restrict F).obj Z)).hom ≫
        (restrict F).obj Y ◁ (exchange F X Z).hom := by
  apply Hom.ext
  change (α_ X.1 Y.1 Z.1).hom ≫ ((Y ⊗ Z).2.β X.1).inv ≫ (α_ Y.1 Z.1 X.1).hom =
    (Y.2.β X.1).inv ▷ Z.1 ≫ (α_ Y.1 X.1 Z.1).hom ≫ Y.1 ◁ (Z.2.β X.1).inv
  simp [Center.tensor_β]

theorem exchange_reverse (X Y : RelativeCenter F) (Z : Center C) :
    (α_ X Y ((restrict F).obj Z)).inv ≫ (exchange F (X ⊗ Y) Z).hom ≫
      (α_ ((restrict F).obj Z) X Y).inv =
    X ◁ (exchange F Y Z).hom ≫ (α_ X ((restrict F).obj Z) Y).inv ≫ (exchange F X Z).hom ▷ Y := by
  apply Hom.ext
  have eq : Z.2.β (X.1 ⊗ Y.1) = crossTests (Z.2.β X.1) (Z.2.β Y.1) := Iso.ext (Z.2.monoidal _ _)
  change (α_ X.1 Y.1 Z.1).inv ≫ (Z.2.β (X.1 ⊗ Y.1)).inv ≫ (α_ Z.1 X.1 Y.1).inv =
    X.1 ◁ (Z.2.β Y.1).inv ≫ (α_ X.1 Z.1 Y.1).inv ≫ (Z.2.β X.1).inv ▷ Y.1
  rw [eq]
  simp [crossTests]

end CatLib.RelativeCenter
