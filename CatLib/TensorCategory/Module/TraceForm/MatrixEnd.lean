/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:03:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.Adjoint
public import CatLib.TensorCategory.Module.InternalEnd
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The matrix presentation of the internal end of a right module -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.MatrixEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : RightModules A} {H : C} (a : ModuleInternalHom C M M H)
local notation "J" => M.A
local notation "D" => (M.Aᘁ : C)
local notation "W" => M.A ⊗ (M.Aᘁ : C)

def inc : H ⟶ W := tensorRightHomEquiv H J D J a.eval.f

variable (M) in
def applyMatrix : (W) ⊗ J ⟶ J := (tensorRightHomEquiv (W) J D J).symm (𝟙 (W))

def proj : W ⟶ H :=
  a.homEquiv.symm (averageHom h (tensorModule A (W) M) M (applyMatrix M))

theorem uncurry {X : C} (f : X ⟶ H) :
    (tensorRightHomEquiv X J D J).symm (f ≫ inc a) = (a.homEquiv f).f := by
  rw [tensorRightHomEquiv_symm_naturality,inc,Equiv.symm_apply_apply,a.homEquiv_eq]
  change f ▷ (J) ≫ a.eval.f = (f ⊗ₘ 𝟙 (J)) ≫ a.eval.f
  rw [tensorHom_id]

theorem projected {X : C} (f : X ⟶ W) :
    a.homEquiv (f ≫ proj h a) = averageHom h (tensorModule A X M) M
      ((tensorRightHomEquiv X J D J).symm f) := by
  have nat : a.homEquiv (f ≫ proj h a) = f ⊵ₗ M ≫ a.homEquiv (proj h a) := by
    rw [a.homEquiv_eq (f ≫ proj h a),a.homEquiv_eq (proj h a)]
    change (f ≫ proj h a) ⊵ₗ M ≫ a.eval = f ⊵ₗ M ≫ proj h a ⊵ₗ M ≫ a.eval
    rw [comp_actionHomLeft,Category.assoc]
  rw [nat,proj,Equiv.apply_symm_apply]
  erw [← averageHom_pre h (K := M) (f ⊵ₗ M)]
  have w : (f ⊵ₗ M).f = f ▷ (J) := tensorHom_id _ _
  erw [w,applyMatrix,← tensorRightHomEquiv_symm_naturality,Category.comp_id]
  rfl

@[reassoc (attr := simp)] theorem split : inc a ≫ proj h a = 𝟙 H := by
  apply a.homEquiv.injective
  rw [projected,inc,Equiv.symm_apply_apply,averageHom_fixed]
  rfl

theorem unit : ModuleInternalHom.identity a ≫ inc a = η_ J D := by
  apply (tensorRightHomEquiv (𝟙_ C) J D J).symm.injective
  rw [uncurry,ModuleInternalHom.identity,Equiv.apply_symm_apply]
  change (λ_ (J)).hom = η_ J D ▷ (J) ≫ (α_ (J) (D) (J)).hom ≫ (J) ◁ ε_ J D ≫ (ρ_ (J)).hom
  rw [ExactPairing.evaluation_coevaluation_assoc]
  simp

variable (M) in
def contract : (W) ⊗ (W) ⟶ W :=
  𝟙 ((W) ⊗ (W)) ⊗≫ (J) ◁ ε_ J D ▷ (D) ⊗≫ 𝟙 (W)

theorem mul : ModuleInternalHom.composition a a a ≫ inc a =
    (inc a ⊗ₘ inc a) ≫ contract M := by
  apply (tensorRightHomEquiv (H ⊗ H) J D J).symm.injective
  rw [uncurry,ModuleInternalHom.composition,Equiv.apply_symm_apply]
  have ev : inc a ▷ (J) ≫ (α_ (J) (D) (J)).hom ≫ (J) ◁ ε_ J D ≫ (ρ_ (J)).hom = a.eval.f := by
    exact (tensorRightHomEquiv H J D J).symm_apply_apply a.eval.f
  change (α_ H H (J)).hom ≫ (𝟙 H ⊗ₘ a.eval.f) ≫ a.eval.f =
    ((inc a ⊗ₘ inc a) ≫ contract M) ▷ (J) ≫
      (α_ (J) (D) (J)).hom ≫ (J) ◁ ε_ J D ≫ (ρ_ (J)).hom
  rw [id_tensorHom,← ev,tensorHom_def',whiskerLeft_comp,Category.assoc,
    whisker_exchange_assoc (inc a)]
  unfold contract
  calc
    _ = 𝟙 ((H ⊗ H) ⊗ (J)) ⊗≫ (H ◁ inc a) ▷ (J) ⊗≫ inc a ▷ ((W) ⊗ (J)) ⊗≫
      (J) ◁ (((D) ⊗ (J)) ◁ ε_ J D ≫ ε_ J D ▷ (𝟙_ C)) ⊗≫ 𝟙 (J) := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

theorem identity_formula :
    ModuleInternalHom.identity a = η_ J D ≫ proj h a := by rw [← unit a,Category.assoc,split,Category.comp_id]

theorem product_formula :
    ModuleInternalHom.composition a a a = (inc a ⊗ₘ inc a) ≫ contract M ≫ proj h a := by
  rw [← Category.assoc,← mul a,Category.assoc,split,Category.comp_id]

/-- Closing a composite of rectangular maps against the pivotal trace
gives the trace of the two adjoint transposes. -/
theorem transpose_trace (p : PivotalStructure C) {X Y : C}
    (f : X ⊗ Y ⟶ Y) (g : Y ⟶ X ⊗ Y) :
    letI := reversePairing p Y
    p.leftTrace (f ≫ g) = p.leftTrace
      (tensorRightHomEquiv X Y (Yᘁ) Y f ≫ (tensorRightHomEquiv Y (Yᘁ) Y X).symm g) := by
  let := reversePairing p Y
  have z := pivotalTrace_close_right p (f ≫ g)
  have t : (𝟙 X ⊗≫ X ◁ η_ Y (Yᘁ) ⊗≫ (f ≫ g) ▷ (Yᘁ : C) ⊗≫
      X ◁ (pivot p Y ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ)) ⊗≫ 𝟙 X) =
      tensorRightHomEquiv X Y (Yᘁ) Y f ≫ (tensorRightHomEquiv Y (Yᘁ) Y X).symm g := by
    change (𝟙 X ⊗≫ X ◁ η_ Y (Yᘁ) ⊗≫ (f ≫ g) ▷ (Yᘁ : C) ⊗≫
      X ◁ ε_ (Yᘁ : C) Y ⊗≫ 𝟙 X) = _
    dsimp [tensorRightHomEquiv]
    monoidal
  dsimp only at z
  rw [show (p.iso.hom.app Y) = pivot p Y from rfl,t,
    ← Category.assoc _ (p.iso.hom.app X ▷ _),← comp_whiskerRight] at z
  exact z

end CatLib.FrobeniusPairing.MatrixEnd
