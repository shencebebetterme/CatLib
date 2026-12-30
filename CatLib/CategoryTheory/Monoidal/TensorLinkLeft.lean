/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:06:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkNormalization
public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers

/-! # Tensor links commuting with one left translation -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {B X Y : C} {B' X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}

/-- Compatibility with a fixed left translation is preserved under taking
products, and determines all translates of an arrow from its value at the unit. -/
def Against (P : TensorLink F X X') (q : F ⋙ tensorLeft B' ≅ tensorLeft B ⋙ F) : Prop :=
  ∀ A, (α_ B' (F.obj A) X').hom ≫ B' ◁ (P.app A).hom ≫ q.hom.app (A ⊗ X) =
    q.hom.app A ▷ X' ≫ (P.app (B ⊗ A)).hom ≫ F.map (α_ B A X).hom

namespace Against
variable {q : F ⋙ tensorLeft B' ≅ tensorLeft B ⋙ F}

private theorem left_natural {A M : C} (f : A ⟶ M) :
    B' ◁ F.map f ≫ q.hom.app M = q.hom.app A ≫ F.map (B ◁ f) :=
  q.hom.naturality f

theorem unit (q : F ⋙ tensorLeft B' ≅ tensorLeft B ⋙ F) :
    (TensorLink.unit F).Against q := by
  intro A
  simp only [TensorLink.unit,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerLeft_comp,assoc]
  rw [left_natural,← rightUnitor_tensor_hom_assoc]
  erw [rightUnitor_naturality_assoc,← F.map_comp,
    rightUnitor_tensor_inv,assoc,Iso.inv_hom_id,comp_id]
  rfl

theorem mul (p : P.Against q) (r : Q.Against q) : (P.mul Q).Against q := by
  intro A
  simp only [TensorLink.mul,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,whiskerRightIso_hom,
    whiskerLeft_comp,assoc]
  rw [left_natural,← pentagon_inv_hom_hom_hom_inv_assoc,← associator_naturality_middle_assoc,
    reassoc_of% (r (A ⊗ X)),← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,assoc,p,
    comp_whiskerRight,comp_whiskerRight,assoc,assoc,Q.natural_assoc,
    ← associator_inv_naturality_left_assoc]
  simp only [← F.map_comp,pentagon]
  rfl

theorem power (p : P.Against q) (n : ℕ) : (P.power n).Against q := by
  induction n with
  | zero => exact unit q
  | succ n ih => exact ih.mul p


variable {f : X ⟶ Y} {g : X' ⟶ Y'}

/-- The square at the unit can be tested after normalizing the two links. -/
theorem at_unit (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (h : g ≫ (Q.value e).hom = (P.value e).hom ≫ F.map f) :
    F.obj (𝟙_ C) ◁ g ≫ (Q.app (𝟙_ C)).hom =
      (P.app (𝟙_ C)).hom ≫ F.map ((𝟙_ C) ◁ f) := by
  simp only [value,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,whiskerRightIso_hom,assoc] at h
  rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,← F.map_comp,← leftUnitor_naturality,
    F.map_comp] at h
  rw [cancel_epi,cancel_epi] at h
  simpa only [← assoc,cancel_mono] using h

/-- Propagate one comparison square through one left translation. -/
theorem step (p : P.Against q) (r : Q.Against q) {A : C}
    (a : F.obj A ◁ g ≫ (Q.app A).hom = (P.app A).hom ≫ F.map (A ◁ f)) :
    F.obj (B ⊗ A) ◁ g ≫ (Q.app (B ⊗ A)).hom =
      (P.app (B ⊗ A)).hom ≫ F.map ((B ⊗ A) ◁ f) := by
  apply (cancel_epi (q.hom.app A ▷ X')).mp
  apply (cancel_mono (F.map (α_ B A Y).hom)).mp
  simp only [assoc]
  erw [← whisker_exchange_assoc,← r,
    ← F.map_comp,associator_naturality_right,F.map_comp,← reassoc_of% (p A)]
  erw [associator_naturality_right_assoc B' (F.obj A) g,← whiskerLeft_comp_assoc,a,whiskerLeft_comp,
    assoc,left_natural]

end Against

end CatLib.TensorLink
