/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:19:37 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Functor
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import Mathlib.CategoryTheory.Linear.Basic

/-! # Rotation of invariant tensors without a global pivot -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Bend the first outgoing strand into the last position. The chosen
component supplies a backward cup independent of any ambient pivot. -/
def rotate (V : PivotalPair C) (Y : C) :
    (𝟙_ C ⟶ V.obj ⊗ Y) ≃ₗ[k] (𝟙_ C ⟶ Y ⊗ V.obj) := by
  let P := Pairings.ofLift V.lift
  letI := P.forward
  letI := P.backward
  exact (tensorLeftHomLinearEquiv k (𝟙_ C) V.obj P.dual Y).symm.trans
    ((Linear.homCongr k ((ρ_ P.dual) ≪≫ (λ_ P.dual).symm) (Iso.refl Y)).trans
      (tensorRightHomLinearEquiv k (𝟙_ C) P.dual V.obj Y))

theorem rotate_cup (V : PivotalPair C) {Y : C} (f : (V.objᘁ : C) ⟶ Y) :
    rotate k V Y (η_ V.obj (V.objᘁ) ≫ V.obj ◁ f) =
      (η_ (V.objᘁ : C) ((V.objᘁ : C)ᘁ) ≫ (V.objᘁ : C) ◁ V.lift.inv) ≫ f ▷ V.obj := by
  let P := Pairings.ofLift V.lift
  let := P.backward
  apply (tensorRightHomEquiv (𝟙_ C) P.dual V.obj Y).symm.injective
  change (tensorRightHomEquiv (𝟙_ C) P.dual V.obj Y).symm ((tensorRightHomEquiv (𝟙_ C) P.dual V.obj Y)
    ((((λ_ P.dual).hom ≫ (ρ_ P.dual).inv) ≫
      (tensorLeftHomEquiv (𝟙_ C) V.obj (V.objᘁ) Y).symm (η_ _ _ ≫ V.obj ◁ f)) ≫ 𝟙 _)) =
    (tensorRightHomEquiv (𝟙_ C) P.dual V.obj Y).symm (η_ P.dual V.obj ≫ f ▷ V.obj)
  rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,comp_id,assoc]
  exact congrArg ((λ_ P.dual).hom ≫ ·) ((ρ_ P.dual).inv_hom_id_assoc f)

omit [Preadditive C] [MonoidalPreadditive C] in
theorem exists_cup {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    ∃ g : (Xᘁ : C) ⟶ Y, f = η_ X (Xᘁ) ≫ X ◁ g := by
  let e := tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Y
  refine ⟨(ρ_ _).inv ≫ e.symm f, e.symm.injective ?_⟩
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,Iso.hom_inv_id_assoc]

/-- Any presentation of a pivotal object by two pairings gives the
same rotation. In particular one can use the images of the original cups. -/
theorem rotate_pairings {X Y : C} (P : Pairings X) (f : P.dual ⟶ Y) :
    rotate k ⟨X,P.liftIso⟩ Y (P.forward.coevaluation' ≫ X ◁ f) =
      P.backward.coevaluation' ≫ f ▷ X := by
  have ca := rightDualIso_coevaluation (RightRigidCategory.rightDual X).exact P.forward
  have cb := rightDualIso_coevaluation (RightRigidCategory.rightDual P.dual).exact P.backward
  change η_ X (Xᘁ) ≫ X ◁ P.firstIso.hom = _ at ca
  change η_ P.dual (P.dualᘁ) ≫ P.dual ◁ P.secondIso.inv = _ at cb
  rw [← ca,assoc,← whiskerLeft_comp, rotate_cup k ⟨X,P.liftIso⟩, ← cb]
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ≫
    (Xᘁ : C) ◁ (P.firstIso.invᘁ ≫ P.secondIso.inv)) ≫ (P.firstIso.hom ≫ f) ▷ X = _
  rw [whiskerLeft_comp,← assoc,coevaluation_comp_rightAdjointMate]
  simp only [assoc,comp_whiskerRight]
  rw [← whisker_exchange_assoc P.firstIso.inv P.secondIso.inv, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id,id_whiskerRight,id_comp]


theorem rotate_natural (V : PivotalPair C) {Y Z : C} (f : 𝟙_ C ⟶ V.obj ⊗ Y) (g : Y ⟶ Z) :
    rotate k V Z (f ≫ V.obj ◁ g) = rotate k V Y f ≫ g ▷ V.obj := by
  obtain ⟨t,rfl⟩ := exists_cup f
  rw [assoc,← whiskerLeft_comp,rotate_cup,rotate_cup,comp_whiskerRight]
  simp only [assoc]

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Monoidal]

/-- Tensor functors intertwine the two bends even if they are not full. -/
theorem rotate_map (V : PivotalPair C) {Y : C} (f : 𝟙_ C ⟶ V.obj ⊗ Y) :
    rotate k (image F V) (F.obj Y) (ε F ≫ F.map f ≫ δ F V.obj Y) =
      ε F ≫ F.map (rotate k V Y f) ≫ δ F Y V.obj := by
  obtain ⟨g,rfl⟩ := exists_cup f
  let P := Pairings.ofLift V.lift
  let Q := push F P
  have eq : (image F V).lift = Q.liftIso := Iso.ext (push_ofLift F V.lift).symm
  have h := rotate_pairings k Q (F.map g)
  change rotate k ⟨F.obj V.obj,Q.liftIso⟩ (F.obj Y)
    ((ε F ≫ F.map (η_ V.obj (V.objᘁ)) ≫ δ F V.obj (V.objᘁ)) ≫ F.obj V.obj ◁ F.map g) =
    (ε F ≫ F.map (η_ (V.objᘁ : C) ((V.objᘁ : C)ᘁ) ≫ (V.objᘁ : C) ◁ V.lift.inv) ≫
       δ F (V.objᘁ) V.obj) ≫ F.map g ▷ F.obj V.obj at h
  rw [← eq] at h
  rw [rotate_cup,F.map_comp,F.map_comp]
  simp only [assoc,δ_natural_left,δ_natural_right] at h ⊢
  exact h

end CatLib.FusionCenter.PivotalPair
