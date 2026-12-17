/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:24:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenter
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Retracts in a relative Drinfeld center

A splitting of a relative central idempotent in the ambient category induces
a splitting in the relative center. In particular relative centers over
idempotent complete categories are idempotent complete.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
namespace CatLib.RelativeCenter
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : D ⥤ C} [F.Monoidal] {X : RelativeCenter F} (p : X ⟶ X)
  {Y : C} (i : Y ⟶ X.1) (r : X.1 ⟶ Y) (hi : i ≫ r = 𝟙 Y) (hp : r ≫ i = p.f)

include hi hp in
@[reassoc] private theorem incl_proj (U : D) : i ▷ F.obj U ≫ (X.2.β U).hom ≫ F.obj U ◁ p.f =
    i ▷ F.obj U ≫ (X.2.β U).hom := by
  rw [← p.comm, ← Category.assoc, ← comp_whiskerRight, ← hp, ← Category.assoc, hi, Category.id_comp]

/-- The crossing of a retract is obtained by including, crossing and projecting. -/
def retractCrossing (U : D) : Y ⊗ F.obj U ≅ F.obj U ⊗ Y where
  hom := i ▷ _ ≫ (X.2.β U).hom ≫ _ ◁ r
  inv := _ ◁ i ≫ (X.2.β U).inv ≫ r ▷ _
  hom_inv_id := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, hp]
    rw [incl_proj_assoc p i r hi hp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hi, id_whiskerRight]
  inv_hom_id := by
    simp only [Category.assoc, ← comp_whiskerRight_assoc, hp, p.comm_assoc, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp]
    rw [← hp, Category.assoc r i, hi, Category.comp_id, hi]
    simp

@[reassoc] theorem retractCrossing_incl (U : D) :
    (retractCrossing p i r hi hp U).hom ≫ F.obj U ◁ i = i ▷ F.obj U ≫ (X.2.β U).hom := by
  change (i ▷ _ ≫ _ ≫ _ ◁ r) ≫ _ ◁ i = _
  rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, hp, incl_proj p i r hi hp]

/-- Lift an ambient splitting to a relative central object on the chosen summand. -/
def retractObj : RelativeCenter F := ⟨Y, {
  β := retractCrossing p i r hi hp
  naturality {U V} f := by
    let : IsSplitMono i := ⟨⟨r, hi⟩⟩
    let : Mono (F.obj V ◁ i) := inferInstanceAs (Mono ((tensorLeft (F.obj V)).map i))
    apply (cancel_mono (F.obj V ◁ i)).mp
    rw [Category.assoc, retractCrossing_incl, whisker_exchange_assoc, X.2.naturality,
      Category.assoc, ← whisker_exchange, retractCrossing_incl_assoc]
  monoidal U V := by
    let : IsSplitMono i := ⟨⟨r, hi⟩⟩
    let : Mono (F.obj (U ⊗ V) ◁ i) := inferInstanceAs (Mono ((tensorLeft (F.obj (U ⊗ V))).map i))
    apply (cancel_mono (F.obj (U ⊗ V) ◁ i)).mp
    let m := (Functor.Monoidal.μIso F U V).hom
    let a := retractCrossing p i r hi hp U
    let b := retractCrossing p i r hi hp V
    change (Y ◁ m ≫ _) ≫ _ ◁ i = ((α_ _ _ _).inv ≫ a.hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ b.hom ≫
      (α_ _ _ _).inv ≫ m ▷ Y) ≫ _ ◁ i
    rw [Category.assoc, retractCrossing_incl, whisker_exchange_assoc, X.2.monoidal]
    simp only [Category.assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      retractCrossing_incl, whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, retractCrossing_incl, comp_whiskerRight,
      Category.assoc, ← associator_inv_naturality_left_assoc] }⟩

/-- The inclusion of the relative central summand. -/
def retractIncl : retractObj p i r hi hp ⟶ X :=
  ⟨i, fun U => (retractCrossing_incl p i r hi hp U).symm⟩

/-- The projection onto the relative central summand. -/
def retractProj : X ⟶ retractObj p i r hi hp :=
  ⟨r, fun U => by
    change r ▷ _ ≫ i ▷ _ ≫ (X.2.β U).hom ≫ _ ◁ r = _
    rw [← comp_whiskerRight_assoc, hp, p.comm_assoc, ← whiskerLeft_comp, ← hp, Category.assoc, hi,
      Category.comp_id]⟩

instance [IsIdempotentComplete C] : IsIdempotentComplete (RelativeCenter F) where
  idempotents_split X p h := by
    obtain ⟨Y, i, r, hi, hp⟩ := IsIdempotentComplete.idempotents_split X.1 p.f (congrArg Hom.f h)
    exact ⟨retractObj p i r hi hp, retractIncl p i r hi hp, retractProj p i r hi hp,
      Hom.ext hi, Hom.ext hp⟩

end CatLib.RelativeCenter
