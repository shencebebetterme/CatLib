/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:34:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Ext
public import CatLib.TensorCategory.Module.MoritaSecondDual

/-! # The regular action end with explicit tensor-dual projections -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

def Dinatural {B : C} (p : ∀ X : C, B ⟶ X ⊗ (Xᘁ)) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), p X ≫ f ▷ (Xᘁ) = p Y ≫ Y ◁ (fᘁ)

/-- The end in §7.3, characterized by its projections. -/
structure Universal {A : C} (π : ∀ X : C, A ⟶ X ⊗ (Xᘁ)) : Prop where
  dinat : Dinatural π
  universal : ∀ {B : C} (p : ∀ X, B ⟶ X ⊗ (Xᘁ)), Dinatural p →
    ∃! a : B ⟶ A, ∀ X, a ≫ π X = p X

theorem transpose {B X Y Z : C} (f : X ⟶ Y) (a : B ⊗ Y ⟶ Z) :
    tensorRightHomEquiv B X (Xᘁ) Z (B ◁ f ≫ a) =
      tensorRightHomEquiv B Y (Yᘁ) Z a ≫ Z ◁ (fᘁ) := by
  simp only [tensorRightHomEquiv,Equiv.coe_fn_mk,comp_whiskerRight,assoc]
  rw [← whisker_exchange,← associator_inv_naturality_right_assoc,← whiskerLeft_comp_assoc,
    coevaluation_comp_rightAdjointMate,whiskerLeft_comp,assoc,associator_inv_naturality_middle_assoc]

theorem transpose_dinat {B : C} (a : tensorLeft B ⟶ 𝟭 C) :
    Dinatural (fun X => tensorRightHomEquiv B X (Xᘁ) X (a.app X)) := by
  intro X Y f
  have e : B ◁ f ≫ a.app Y = a.app X ≫ f := a.naturality f
  rw [← tensorRightHomEquiv_naturality,← transpose,e]

def untranspose {B : C} (p : ∀ X, B ⟶ X ⊗ (Xᘁ)) (h : Dinatural p) : tensorLeft B ⟶ 𝟭 C where
  app X := (tensorRightHomEquiv B X (Xᘁ) X).symm (p X)
  naturality X Y f := by
    apply (tensorRightHomEquiv B X (Xᘁ) Y).injective
    change tensorRightHomEquiv _ _ _ _ (B ◁ f ≫ _) = tensorRightHomEquiv _ _ _ _ (_ ≫ f)
    rw [transpose,tensorRightHomEquiv_naturality,Equiv.apply_symm_apply,Equiv.apply_symm_apply,h f]

end CatLib.AdjointEnd

namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "U" => right k C C
local notation "I" => identity k C C

abbrev obj := (U).obj (I)
def families (B : C) : (B ⟶ obj k C) ≃ (tensorLeft B ⟶ 𝟭 C) :=
  (homEquiv k (adj k C C) B (I)).toEquiv

def projection (X : C) : obj k C ⟶ X ⊗ (Xᘁ) :=
  tensorRightHomEquiv _ X (Xᘁ) X ((families k C _ (𝟙 _)).app X)

theorem component {B : C} (a : B ⟶ obj k C) (X : C) :
    a ≫ projection k C X = tensorRightHomEquiv B X (Xᘁ) X ((families k C B a).app X) := by
  apply (tensorRightHomEquiv _ X (Xᘁ) X).symm.injective
  rw [tensorRightHomEquiv_symm_naturality,projection,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change a ▷ X ≫ (𝟙 _ ▷ X ≫ _) = a ▷ X ≫ _
  rw [id_whiskerRight,id_comp]

theorem regular : Universal (projection k C) where
  dinat := transpose_dinat (families k C _ (𝟙 _))
  universal {B} p h := by
    refine ⟨(families k C B).symm (untranspose p h),fun X => ?_,fun a ha => ?_⟩
    · rw [component,Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply _ _
    apply (families k C B).injective
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext X
    apply (tensorRightHomEquiv B X (Xᘁ) X).injective
    rw [← component,ha]
    exact (Equiv.apply_symm_apply _ _).symm

end CatLib.AdjointEnd
