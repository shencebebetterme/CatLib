/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:01:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal
public import Mathlib.CategoryTheory.Limits.Shapes.End

/-! # The coend criterion for centralizability -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]

open Limits Opposite
variable {A B : D ⥤ C} {N : C} [∀ i : D, HasRightDual (B.obj i)]

/-- The integrand at (i,j) is the dual of B(i) tensored with A(j). -/
def integrand (A B : D ⥤ C) [∀ i : D, HasRightDual (B.obj i)] : Dᵒᵖ ⥤ D ⥤ C where
  obj i := A ⋙ tensorLeft ((B.obj i.unop)ᘁ)
  map f :=
    { app j := (B.map f.unop)ᘁ ▷ A.obj j
      naturality _ _ g := whisker_exchange _ _ }
  map_id i := by ext; simp
  map_comp f g := by ext; simp [comp_rightAdjointMate,comp_whiskerRight]

theorem slide {X Y Z : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) (p : Z ⟶ X ⊗ N) :
    fᘁ ▷ Z ≫ (tensorLeftHomEquiv Z X (Xᘁ) N).symm p =
      (tensorLeftHomEquiv Z Y (Yᘁ) N).symm (p ≫ f ▷ N) := by
  dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]
  rw [whiskerLeft_comp,← whisker_exchange_assoc,assoc,associator_inv_naturality_left_assoc,
    associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc,rightAdjointMate_comp_evaluation]

def Family.coeff (p : Family A B N) (i : D) : (B.obj i)ᘁ ⊗ A.obj i ⟶ N :=
  (tensorLeftHomEquiv _ (B.obj i) _ _).symm (p.app i)

theorem Family.dinatural (p : Family A B N) {i j : D} (f : i ⟶ j) :
    ((integrand A B).map f.op).app i ≫ p.coeff i =
      ((integrand A B).obj (op j)).map f ≫ p.coeff j := by
  change (B.map f)ᘁ ▷ A.obj i ≫ p.coeff i = (B.obj j)ᘁ ◁ A.map f ≫ p.coeff j
  rw [coeff,coeff,slide,← p.natural,tensorLeftHomEquiv_symm_naturality]

def ofCowedge (c : Cowedge (integrand A B)) : Family A B c.pt where
  app i := tensorLeftHomEquiv (A.obj i) (B.obj i) _ _ (c.π i)
  naturality i j f := by
    apply (tensorLeftHomEquiv (A.obj i) (B.obj j) (B.obj j)ᘁ _).symm.injective
    change (tensorLeftHomEquiv _ _ _ _).symm (A.map f ≫ _) =
      (tensorLeftHomEquiv _ _ _ _).symm (_ ≫ B.map f ▷ _)
    rw [tensorLeftHomEquiv_symm_naturality,← slide,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (Cowedge.condition c f).symm

theorem Family.post_coeff (p : Family A B N) {L : C} (g : N ⟶ L) (i : D) :
    (p.post g).coeff i = p.coeff i ≫ g := by
  apply (tensorLeftHomEquiv _ (B.obj i) _ _).injective
  rw [coeff,coeff,tensorLeftHomEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def Universal.cowedge (p : Universal A B) : Cowedge (integrand A B) :=
  Cowedge.mk p.obj p.part.coeff (fun _ _ f => p.part.dinatural f)

def Universal.isColimit (p : Universal A B) : IsColimit p.cowedge := by
  refine Multicofork.IsColimit.mk _ (fun c => p.desc (ofCowedge c)) ?_ ?_
  · intro c i
    change p.part.coeff i ≫ p.desc (ofCowedge c) = c.π i
    rw [← Family.post_coeff,Family.coeff,Family.post_app,p.fac]
    exact Equiv.symm_apply_apply _ _
  · intro c g h
    apply p.hom_ext
    intro i
    rw [p.fac]
    apply (tensorLeftHomEquiv _ (B.obj i) (B.obj i)ᘁ _).symm.injective
    change (p.part.post g).coeff i = (ofCowedge c).coeff i
    rw [Family.post_coeff]
    exact (h i).trans (Equiv.symm_apply_apply _ _).symm

def universalOfColimit (c : Cowedge (integrand A B)) (t : IsColimit c) : Universal A B where
  obj := c.pt
  part := ofCowedge c
  bij L := by
    have d (i : D) : (ofCowedge c).coeff i = c.π i := Equiv.symm_apply_apply _ _
    constructor
    · intro f g e
      apply Cowedge.IsColimit.hom_ext t
      intro i
      rw [← d,← Family.post_coeff,← Family.post_coeff,e]
    · intro p
      refine ⟨Cowedge.IsColimit.desc t p.coeff (fun _ _ f => p.dinatural f),?_⟩
      ext i
      apply (tensorLeftHomEquiv _ (B.obj i) (B.obj i)ᘁ _).symm.injective
      exact ((Family.post_coeff _ _ _).trans (by rw [d,Cowedge.IsColimit.π_desc]; rfl))

theorem coend_iff : Nonempty (Universal A B) ↔ HasCoend (integrand A B) :=
  ⟨fun ⟨p⟩ => ⟨⟨p.cowedge,p.isColimit⟩⟩,fun _ =>
    ⟨universalOfColimit (colimit.cocone _) (colimit.isColimit _)⟩⟩

def ofCoends (T : C ⥤ C) [∀ i : C, HasRightDual (T.obj i)] [∀ X, HasCoend (integrand (tensorLeft X) T)] : Centralizer T :=
  fun X => universalOfColimit (A := tensorLeft X) (colimit.cocone _) (colimit.isColimit _)

end CatLib.HopfDouble
