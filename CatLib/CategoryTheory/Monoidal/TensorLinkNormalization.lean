/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:42:43 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatLib.CategoryTheory.Monoidal.TensorLink

/-! # Normalizing a comparison of translations at the unit -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option maxHeartbeats 950000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {A B U V X Y Z W : C} {A' B' U' V' X' Y' Z' W' : D}
set_option backward.isDefEq.respectTransparency false
variable {P : TensorLink F X X'} {Q : TensorLink F Y Y'} {R : TensorLink F Z Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a : Y ⟶ Z} {b : Y' ⟶ Z'}

variable (e : 𝟙_ D ≅ F.obj (𝟙_ C))

def value (P : TensorLink F X X') : X' ≅ F.obj X :=
  (λ_ _).symm ≪≫ whiskerRightIso e X' ≪≫ P.app _ ≪≫ F.mapIso (λ_ X)

def μ (P : TensorLink F X X') (A : C) : F.obj A ⊗ F.obj X ≅ F.obj (A ⊗ X) :=
  whiskerLeftIso _ (P.value e).symm ≪≫ P.app A

@[reassoc] theorem μ_natural (P : TensorLink F X X') {A B : C} (f : A ⟶ B) :
    F.map f ▷ F.obj X ≫ (P.μ e B).hom = (P.μ e A).hom ≫ F.map (f ▷ X) := by
  simp only [μ,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,assoc]
  rw [← whisker_exchange_assoc,P.natural]

@[reassoc] theorem Pairs.value_natural (h : P.Pairs Q f g) :
    g ≫ (Q.value e).hom = (P.value e).hom ≫ F.map f := by
  simp only [value,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,whiskerRightIso_hom,assoc]
  rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,reassoc_of% (h _),
    ← F.map_comp,← F.map_comp,leftUnitor_naturality]

@[reassoc] theorem Lifts.natural (h : P.Lifts Q f) (A : C) :
    F.obj A ◁ F.map f ≫ (Q.μ e A).hom = (P.μ e A).hom ≫ F.map (A ◁ f) := by
  obtain ⟨g,h⟩ := h
  have v : F.map f ≫ (Q.value e).inv = (P.value e).inv ≫ g := by
    rw [Iso.eq_inv_comp,← assoc,Iso.comp_inv_eq,h.value_natural]
  simp only [μ,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,assoc]
  rw [← whiskerLeft_comp_assoc,v,whiskerLeft_comp,assoc,h]

theorem value_mul (P : TensorLink F X X') (Q : TensorLink F Y Y') :
    ((P.mul Q).value e).hom =
      (P.value e).hom ▷ Y' ≫ (Q.app X).hom := by
  simp only [value,mul,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,whiskerRightIso_hom,
    comp_whiskerRight,assoc]
  rw [Q.natural,← F.map_comp,leftUnitor_tensor_hom,Iso.hom_inv_id_assoc]
  monoidal

theorem value_tensor (P : TensorLink F X X') (Q : TensorLink F Y Y') :
    ((P.mul Q).value e).hom = ((P.value e).hom ⊗ₘ (Q.value e).hom) ≫ (Q.μ e X).hom := by
  simp only [μ,Iso.trans_hom,whiskerLeftIso_hom,Iso.symm_hom,tensorHom_def,assoc]
  rw [← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,id_comp,value_mul]

theorem μ_mul (P : TensorLink F X X') (Q : TensorLink F Y Y') (A : C) :
    (α_ (F.obj A) (F.obj X) (F.obj Y)).hom ≫ F.obj A ◁ (Q.μ e X).hom ≫
      ((P.mul Q).μ e A).hom =
    (P.μ e A).hom ▷ F.obj Y ≫ (Q.μ e (A ⊗ X)).hom ≫ F.map (α_ A X Y).hom := by
  have w : (Q.μ e X).hom ≫ ((P.mul Q).value e).inv = (P.value e).inv ⊗ₘ (Q.value e).inv := by
    rw [Iso.comp_inv_eq,value_tensor,← assoc,tensorHom_comp_tensorHom,Iso.inv_hom_id,
      Iso.inv_hom_id,id_tensorHom_id,id_comp]
  change _ ≫ _ ≫ F.obj A ◁ ((P.mul Q).value e).inv ≫ _ = _
  rw [← whiskerLeft_comp_assoc,w]
  simp only [μ,mul,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,comp_whiskerRight,assoc,tensorHom_def]
  rw [whiskerLeft_comp,assoc,associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle_assoc,Iso.hom_inv_id_assoc,whisker_exchange_assoc]

theorem Pairs.braiding [BraidedCategory C] [BraidedCategory D]
    (h : (P.mul Q).Pairs (Q.mul P) (β_ X Y).hom (β_ X' Y').hom) :
    (Q.μ e X).hom ≫ F.map (β_ X Y).hom = (β_ _ _).hom ≫ (P.μ e Y).hom := by
  have t := h.value_natural e
  rw [value_tensor,value_tensor,assoc,← BraidedCategory.braiding_naturality_assoc] at t
  exact (cancel_epi _).mp t.symm

end CatLib.TensorLink
