/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:41:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Comparing actions of individual tensor factors along a functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option maxHeartbeats 950000
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {A B U V X Y Z W : C} {A' B' U' V' X' Y' Z' W' : D}
set_option backward.isDefEq.respectTransparency false

/-- An isomorphism intertwining two right translations. There is no
assumption that F already has a tensor structure. -/
structure TensorLink (F : C ⥤ D) (X : C) (X' : D) where
  app (A : C) : F.obj A ⊗ X' ≅ F.obj (A ⊗ X)
  natural {A B : C} (f : A ⟶ B) :
    F.map f ▷ X' ≫ (app B).hom = (app A).hom ≫ F.map (f ▷ X)

namespace TensorLink
attribute [reassoc] natural

def unit (F : C ⥤ D) : TensorLink F (𝟙_ C) (𝟙_ D) where
  app A := ρ_ _ ≪≫ F.mapIso (ρ_ A).symm
  natural f := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,rightUnitor_naturality_assoc,
      assoc,← Functor.map_comp]
    rw [rightUnitor_inv_naturality]

def mul (P : TensorLink F X X') (Q : TensorLink F Y Y') :
    TensorLink F (X ⊗ Y) (X' ⊗ Y') where
  app A := (α_ _ _ _).symm ≪≫ whiskerRightIso (P.app A) _ ≪≫ Q.app _ ≪≫ F.mapIso (α_ _ _ _)
  natural {A B} f := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerRightIso_hom,assoc]
    rw [associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,P.natural,
      comp_whiskerRight,assoc,Q.natural_assoc,← F.map_comp,← F.map_comp,associator_naturality_left]

/-- The same square at all translates. -/
def Pairs (P : TensorLink F X X') (Q : TensorLink F Y Y') (f : X ⟶ Y) (g : X' ⟶ Y') :=
  ∀ A, F.obj A ◁ g ≫ (Q.app A).hom = (P.app A).hom ≫ F.map (A ◁ f)

def Lifts (P : TensorLink F X X') (Q : TensorLink F Y Y') (f : X ⟶ Y) :=
  ∃ g, P.Pairs Q f g

variable {P : TensorLink F X X'} {Q : TensorLink F Y Y'} {R : TensorLink F Z Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {a : Y ⟶ Z} {b : Y' ⟶ Z'}

theorem identity (P : TensorLink F X X') : P.Pairs P (𝟙 _) (𝟙 _) := by
  intro A
  simp

theorem Pairs.comp (h : P.Pairs Q f g) (r : Q.Pairs R a b) :
    P.Pairs R (f ≫ a) (g ≫ b) := by
  intro A
  rw [whiskerLeft_comp,assoc,r,← assoc,h,assoc,whiskerLeft_comp,F.map_comp]

theorem Pairs.inv {e : X ≅ Y} {t : X' ≅ Y'} (h : P.Pairs Q e.hom t.hom) :
    Q.Pairs P e.inv t.inv := by
  intro A
  apply (cancel_epi (F.obj A ◁ t.hom)).mp
  rw [← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,id_comp,← assoc,h,assoc,
    ← F.map_comp,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,CategoryTheory.Functor.map_id,comp_id]

theorem Pairs.right (h : P.Pairs Q f g) (R : TensorLink F Z Z') :
    (P.mul R).Pairs (Q.mul R) (f ▷ Z) (g ▷ Z') := by
  intro A
  simp only [mul,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerRightIso_hom,assoc]
  rw [associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,h,comp_whiskerRight,
    assoc,R.natural_assoc,← F.map_comp,← F.map_comp,associator_naturality_middle]

theorem Pairs.left (h : P.Pairs Q f g) (R : TensorLink F Z Z') :
    (R.mul P).Pairs (R.mul Q) (Z ◁ f) (Z' ◁ g) := by
  intro A
  simp only [mul,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerRightIso_hom,assoc]
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    reassoc_of% (h (A ⊗ Z)),← F.map_comp,← F.map_comp,associator_naturality_right]

theorem Pairs.tensor {T : TensorLink F W W'} {u : Z ⟶ W} {v : Z' ⟶ W'}
    (h : P.Pairs Q f g) (t : R.Pairs T u v) :
    (P.mul R).Pairs (Q.mul T) (f ⊗ₘ u) (g ⊗ₘ v) :=
  by rw [tensorHom_def,tensorHom_def]; exact (h.right R).comp (t.left Q)


theorem assoc_pair (P : TensorLink F X X') (Q : TensorLink F Y Y') (R : TensorLink F Z Z') :
    ((P.mul Q).mul R).Pairs (P.mul (Q.mul R)) (α_ _ _ _).hom (α_ _ _ _).hom := by
  intro A
  simp only [mul,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerRightIso_hom,
    comp_whiskerRight,assoc]
  rw [R.natural_assoc]
  simp only [← F.map_comp]
  rw [pentagon]
  monoidal

theorem left_pair (P : TensorLink F X X') :
    ((unit F).mul P).Pairs P (λ_ _).hom (λ_ _).hom := by
  intro A
  simp only [unit,mul,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerRightIso_hom,
    comp_whiskerRight,assoc]
  rw [P.natural_assoc,← F.map_comp,← F.map_comp,triangle,← comp_whiskerRight,
    Iso.inv_hom_id,id_whiskerRight,CategoryTheory.Functor.map_id,comp_id]
  monoidal

theorem right_pair (P : TensorLink F X X') :
    (P.mul (unit F)).Pairs P (ρ_ _).hom (ρ_ _).hom := by
  intro A
  simp only [unit,mul,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,whiskerRightIso_hom,assoc]
  rw [← F.map_comp,← F.map_comp,← rightUnitor_tensor_hom,Iso.inv_hom_id,CategoryTheory.Functor.map_id,comp_id]
  monoidal

end TensorLink

end CatLib
