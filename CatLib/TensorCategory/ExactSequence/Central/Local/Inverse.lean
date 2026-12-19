/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:15:21 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Descent

/-! # Recovering a central module from a local action -/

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

variable (A : LocalModules (liftAlgebra M)) (B : RightModules M) (X : C)
local notation "U" => underlying A

theorem descend_nat {B D : RightModules M} (f : B ⟶ D) :
    times (𝟙 (U)) f ≫ descend A D = descend A B ≫ times f (𝟙 (U)) :=
  descendedHalfBraiding_natural (T).forget (U) A.obj.A.2 (descend A) (descend_eq A) f

@[reassoc] theorem free_descend :
    rightMap X (U) ≫ (descend A ((T).free.obj X)).f =
      (A.obj.A.2.β X).hom ≫ leftMap X (U) := by
  unfold rightMap leftMap
  erw [assoc,descend_eq,A.obj.A.2.naturality_assoc]
  rfl

theorem free_descend_iso : IsIso (descend A ((T).free.obj X)) := by
  refine @Monad.algebra_iso_of_iso _ _ (T) _ _ _ ?_
  have : IsIso (rightMap X (U) ≫ (descend A ((T).free.obj X)).f) := by
    rw [free_descend]
    infer_instance
  exact IsIso.of_isIso_comp_left (rightMap X (U)) _

instance descend_iso : IsIso (descend A B) := by
  let := free_descend_iso A ((T).obj B.A)
  let := free_descend_iso A B.A
  exact (second_exact (algebra_beck B) (U)).iso (first_exact (algebra_beck B) (U))
    (descend A ((T).free.obj ((T).obj B.A))) (descend A ((T).free.obj B.A)) _
    (descend_nat A _).symm (descend_nat A _).symm (descend_nat A _)

def upstairs : Center (RightModules M) :=
  ⟨(U),{
    β B := asIso (descend A B)
    naturality f := descend_nat A f
    monoidal B D := by
      have e := descendedHalfBraiding_hexagon (T).forget (U) A.obj.A.2 (descend A)
        (descend_eq A) B D
      simp only [asIso_hom]
      rw [Iso.eq_inv_comp,← assoc,← assoc,Iso.eq_comp_inv]
      simpa only [assoc] using e }⟩

theorem recover_crossing :
    ((inducedObj (upstairs A)).2.β X).hom = (A.obj.A.2.β X).hom := by
  apply (cancel_mono (leftMap X (U))).mp
  exact (on_free (upstairs A) X).trans (free_descend A X)

def recoverCenter : inducedObj (upstairs A) ≅ A.obj.A :=
  by
    let f : inducedObj (upstairs A) ⟶ A.obj.A := ⟨𝟙 _,by
      intro X
      erw [id_whiskerRight,whiskerLeft_id,id_comp,comp_id]
      exact (recover_crossing A X).symm⟩
    have : IsIso f.f := inferInstanceAs (IsIso (𝟙 A.obj.A.1))
    exact Center.isoMk f

end CatLib.CentralLocal
