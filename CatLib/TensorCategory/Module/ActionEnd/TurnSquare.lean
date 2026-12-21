/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:12:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Bend

/-! # The square of the turn is the ribbon twist -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "u" => twistElement k C r
local notation "θ" => r.θ.hom.app


theorem twist_cap {D Y : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    Y ◁ θ D ≫ e = θ Y ▷ D ≫ e := by
  obtain ⟨g,rfl⟩ := cap_factor k C e
  have h : g ≫ θ (Dᘁ) = θ Y ≫ g := r.θ.hom.naturality g
  let d : D ⟶ D := θ D
  let y : Y ⟶ Y := θ Y
  let v : Dᘁ ⟶ Dᘁ := θ (Dᘁ)
  change Y ◁ d ≫ g ▷ D ≫ ε_ D (Dᘁ) = y ▷ D ≫ g ▷ D ≫ ε_ D (Dᘁ)
  change g ≫ v = y ≫ g at h
  rw [whisker_exchange_assoc,show (Dᘁ) ◁ d ≫ ε_ D (Dᘁ) = v ▷ D ≫ ε_ D (Dᘁ) from
    r.twist_evaluation (RightRigidCategory.rightDual D).exact,
    ← comp_whiskerRight_assoc,h,comp_whiskerRight,assoc]

theorem twist_cancel {D Y : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    (doubleBraiding Y A).inv ▷ D ≫ (α_ _ _ _).hom ≫ Y ◁ a D ≫ e =
    (Y ◁ θ A) ▷ D ≫ (α_ _ _ _).hom ≫ Y ◁ a D ≫ e := by
  let f : (Y ⊗ A) ⊗ D ⟶ 𝟙_ C := (α_ _ _ _).hom ≫ Y ◁ a D ≫ e
  let y : Y ⟶ Y := θ Y
  let z : D ⟶ D := θ D
  let v : A ⟶ A := θ A
  have h : θ (Y ⊗ A) ▷ D ≫ f = y ▷ A ▷ D ≫ f := by
    have g : A ◁ z ≫ a D = a D ≫ z := act_nat k C z
    have w : Y ◁ z ≫ e = y ▷ D ≫ e := twist_cap k C r e
    rw [← twist_cap k C r f]
    change (Y ⊗ A) ◁ z ≫ f = _
    unfold f
    rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,g,whiskerLeft_comp,
      assoc,w,whisker_exchange_assoc,associator_naturality_left_assoc]
  have n : (doubleBraiding Y A).hom ≫ y ▷ A = y ▷ A ≫ (doubleBraiding Y A).hom := by
    rw [doubleBraiding,Iso.trans_hom,assoc,braiding_naturality_left_assoc,braiding_naturality_right]
  rw [r.tensor] at h
  change ((doubleBraiding Y A).hom ≫ (y ⊗ₘ v)) ▷ D ≫ f = _ at h
  rw [MonoidalCategory.tensorHom_def,← assoc (doubleBraiding Y A).hom,n,assoc (y ▷ A),comp_whiskerRight,assoc,cancel_epi] at h
  change (doubleBraiding Y A).inv ▷ D ≫ f = (Y ◁ v) ▷ D ≫ f
  apply (cancel_epi ((doubleBraiding Y A).hom ▷ D)).mp
  rw [← comp_whiskerRight_assoc,Iso.hom_inv_id,id_whiskerRight,id_comp,
    ← comp_whiskerRight_assoc,h]

theorem turn_square : turn k C ≫ turn k C = θ A := by
  apply act_ext k C
  intro D
  apply cap_injective k C
  rw [comp_whiskerRight,assoc,turn_act,whiskerLeft_comp,assoc,bend_eval,
    associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,
    braiding_inv_naturality_right,comp_whiskerRight,assoc,← comp_whiskerRight_assoc _ (a _),
    turn_act,bend_opposite]
  have h := twist_cancel k C r (ε_ D (Dᘁ))
  simp only [doubleBraiding,Iso.trans_inv,comp_whiskerRight,assoc] at h
  rw [h]
  monoidal

include r in
theorem turn_iso : IsIso (turn k C) := by
  have h : IsIso (turn k C ≫ turn k C) := by rw [turn_square k C r]; infer_instance
  let := mono_of_mono (turn k C) (turn k C)
  let := epi_of_epi (turn k C) (turn k C)
  exact isIso_of_mono_of_epi _

end CatLib.AdjointEnd
