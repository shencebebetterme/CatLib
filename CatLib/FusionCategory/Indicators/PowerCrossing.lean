/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:28:52 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.DoubleDualPeriod
public import CatLib.FusionCategory.Indicators.AdjointTransport

/-! # Iterated pivotal components and the half-braiding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
open Radford
set_option backward.isDefEq.respectTransparency false

@[reassoc]
private theorem tensor_map_left {X Y : C} (f : X ⟶ Y) (T : C) :
    (doubleDual C).map f ▷ (doubleDual C).obj T ≫ (doubleDualTensor Y T).hom =
      (doubleDualTensor X T).hom ≫ (doubleDual C).map (f ▷ T) := by
  simpa only [(doubleDual C).map_id,tensorHom_id] using doubleDualTensor_natural f (𝟙 T)

@[reassoc]
private theorem tensor_map_right {X Y : C} (f : X ⟶ Y) (T : C) :
    (doubleDual C).obj T ◁ (doubleDual C).map f ≫ (doubleDualTensor T Y).hom =
      (doubleDualTensor T X).hom ≫ (doubleDual C).map (T ◁ f) := by
  simpa only [(doubleDual C).map_id,id_tensorHom] using doubleDualTensor_natural (𝟙 T) f

variable (V : PivotalPair C) (b : HalfBraiding V.obj)

/-- The compatibility needed of a double-dual component on a central object. -/
def Crosses : Prop := ∀ T : C,
  V.lift.hom ▷ (doubleDual C).obj T ≫ (doubleDualTensor V.obj T).hom ≫
    (doubleDual C).map (b.β T).hom =
  (b.β ((doubleDual C).obj T)).hom ≫ (doubleDual C).obj T ◁ V.lift.hom ≫
    (doubleDualTensor T V.obj).hom

theorem Crosses.iterate (h : Crosses V b) (r : ℕ) (T : C) :
    (iterLift V r).hom ▷ (power (doubleDual C) r).obj T ≫
      (powerTensor (rightTensorator C) r V.obj T).hom ≫
        (power (doubleDual C) r).map (b.β T).hom =
    (b.β ((power (doubleDual C) r).obj T)).hom ≫
      (power (doubleDual C) r).obj T ◁ (iterLift V r).hom ≫
        (powerTensor (rightTensorator C) r T V.obj).hom := by
  induction r with
  | zero => simp [iterLift,powerTensor,power]
  | succ r ih =>
    let D := doubleDual C
    let F := power D r
    let t := powerTensor (rightTensorator C) r
    let i := (iterLift V r).hom
    change (V.lift.hom ≫ D.map i) ▷ D.obj (F.obj T) ≫
        ((doubleDualTensor _ _).hom ≫ D.map (t V.obj T).hom) ≫ D.map (F.map (b.β T).hom) =
      (b.β (D.obj (F.obj T))).hom ≫ D.obj (F.obj T) ◁ (V.lift.hom ≫ D.map i) ≫
        (doubleDualTensor _ _).hom ≫ D.map (t T V.obj).hom
    rw [comp_whiskerRight,assoc,assoc,tensor_map_left_assoc,whiskerLeft_comp,assoc,
      tensor_map_right_assoc,← D.map_comp,← D.map_comp,ih,D.map_comp,← assoc _ (D.map _),
      ← assoc,h (F.obj T)]
    simp only [assoc,D.map_comp]
    rfl

variable {r : ℕ}

/-- Comparing a central lift with any monoidal return gives a central automorphism. -/
theorem Crosses.comm (h : Crosses V b) (p : Return C r) (T : C) :
    ((iterLift V r).hom ≫ p.iso.inv.app V.obj) ▷ T ≫ (b.β T).hom =
      (b.β T).hom ≫ T ◁ ((iterLift V r).hom ≫ p.iso.inv.app V.obj) := by
  let i := (iterLift V r).hom
  let F := power (doubleDual C) r
  let t := powerTensor (rightTensorator C) r
  have e : (i ⊗ₘ p.iso.hom.app T) ≫ (t V.obj T).hom ≫ F.map (b.β T).hom =
      (b.β T).hom ≫ (p.iso.hom.app T ⊗ₘ i) ≫ (t T V.obj).hom := by
    rw [tensorHom_def',assoc,h.iterate V b r T,← assoc,b.naturality,assoc,
      tensorHom_def,assoc]
    rfl
  apply (cancel_mono (p.iso.hom.app (T ⊗ V.obj))).mp
  rw [assoc,assoc,show (b.β T).hom ≫ p.iso.hom.app (T ⊗ V.obj) =
    p.iso.hom.app (V.obj ⊗ T) ≫ F.map (b.β T).hom from p.iso.hom.naturality _]
  rw [p.tensor,p.tensor,← assoc _ _ (F.map _),← assoc,whiskerRight_comp_tensorHom,
    ← assoc (T ◁ _),whiskerLeft_comp_tensorHom]
  simp only [assoc,Iso.inv_hom_id_app,comp_id]
  exact e

end CatLib.FusionCenter.PivotalPair
