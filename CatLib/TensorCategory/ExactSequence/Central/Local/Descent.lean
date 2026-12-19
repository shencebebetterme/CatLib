/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:14:23 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Local
public import CatLib.CategoryTheory.Monoidal.BraidingDescent

/-! # Descending a local half-braiding through the relative product -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {M : C} [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
local notation "T" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
variable [Canonical M]
local notation "L" => liftAlgebra M
set_option backward.isDefEq.respectTransparency false

variable (A : LocalModules (liftAlgebra M)) (B : RightModules M)

def underlying : RightModules M :=
  RightModules.ofAction (X := A.obj.A.1) {
    act := A.obj.a.f
    unit := congrArg Center.Hom.f A.obj.action.unit
    assoc := by
      have e := congrArg Center.Hom.f A.obj.action.assoc
      simp only [Center.comp_f,Center.associator_inv_f,Center.whiskerRight_f,Center.whiskerLeft_f] at e
      exact e }

omit [Canonical M] [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
    [HasReflexiveCoequalizers C] [Polyad.TensorExact C] in
theorem local_action :
    (A.obj.A.2.β M).hom ≫ ((σ).β A.obj.A.1).hom ≫ A.obj.a.f = A.obj.a.f := by
  rw [← assoc]
  exact congrArg Center.Hom.f A.property

@[reassoc] theorem quotient_action (D : RightModules M) :
    (q B D ▷ M) ≫ (prod B D).a = (α_ B.A D.A M).hom ≫ B.A ◁ D.a ≫ q B D := by
  apply (cancel_epi (α_ B.A D.A M).inv).mp
  rw [Iso.inv_hom_id_assoc,← Canonical.left]
  change (_ ≫ _) ≫ (T).map (q B D) ≫ _ = _
  erw [assoc,← universal B D,whiskerRight_comp_tensorHom_assoc,B.unit,id_tensorHom]
  rfl

theorem balance (D : RightModules M) :
    (B.a ▷ D.A) ≫ q B D =
      (α_ B.A M D.A).hom ≫ B.A ◁ ((σ).β D.A).hom ≫ B.A ◁ D.a ≫ q B D := by
  have h := (balanced B D).condition
  rw [Canonical.eq,assoc,assoc] at h
  exact h

local notation "U" => underlying A

theorem slide :
    (A.obj.A.2.β B.A).hom ▷ M ≫ (α_ B.A A.obj.A.1 M).hom ≫ B.A ◁ A.obj.a.f ≫ q B (U) =
      (α_ A.obj.A.1 B.A M).hom ≫ A.obj.A.1 ◁ B.a ≫ (A.obj.A.2.β B.A).hom ≫ q B (U) := by
  erw [A.obj.A.2.naturality_assoc B.a,A.obj.A.2.monoidal B.A M,assoc,
    Iso.hom_inv_id_assoc,balance B (U)]
  simp only [assoc]
  erw [Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,assoc (A.obj.A.2.β M).hom,
    local_action A]

theorem slide_balance :
    (U).a ▷ B.A ≫ (A.obj.A.2.β B.A).hom ≫ q B (U) =
      (exchange (T) (U).A B.A ≫ (U).A ◁ B.a) ≫ (A.obj.A.2.β B.A).hom ≫ q B (U) := by
  erw [reassoc_of% A.obj.a.comm B.A,Center.tensor_β A.obj.A (L),Canonical.eq]
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,assoc]
  erw [slide A B,Iso.inv_hom_id_assoc]
  rfl

def descend : prod (U) B ⟶ prod B (U) where
  f := (balanced (U) B).desc _ (slide_balance A B)
  h := by
    let f := (balanced (U) B).desc _ (slide_balance A B)
    have e : q (U) B ≫ f = (A.obj.A.2.β B.A).hom ≫ q B (U) := (balanced (U) B).fac _ _
    change (f ▷ M) ≫ _ = _ ≫ f
    apply (cancel_epi (q (U) B ▷ M)).mp
    rw [← comp_whiskerRight_assoc,e,comp_whiskerRight,assoc,quotient_action,
      quotient_action_assoc,e]
    exact slide A B

@[reassoc] theorem descend_eq :
    q (U) B ≫ (descend A B).f = (A.obj.A.2.β B.A).hom ≫ q B (U) :=
  (balanced (U) B).fac _ (slide_balance A B)

end CatLib.CentralLocal
