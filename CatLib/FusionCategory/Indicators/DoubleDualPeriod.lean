/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:27:54 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.RotationPower
public import CatLib.TensorCategory.Distinguished.RadfordPower

/-! # Periods from powers of the double dual -/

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

/-- Apply the double dual repeatedly to a pivotal component. -/
def iterLift (V : PivotalPair C) : ∀ r, V.obj ≅ (power (doubleDual C) r).obj V.obj
  | 0 => Iso.refl _
  | r+1 => V.lift ≪≫ (doubleDual C).mapIso (iterLift V r)

theorem iterLift_natural {V W : PivotalPair C} (f : V ⟶ W) (r : ℕ) :
    f.1 ≫ (iterLift W r).hom = (iterLift V r).hom ≫ (power (doubleDual C) r).map f.1 := by
  induction r with
  | zero => simp [iterLift,power]
  | succ r ih =>
    simp only [iterLift,Iso.trans_hom,Functor.mapIso_hom,power,Functor.comp_map]
    rw [← assoc,f.2,assoc,← Functor.map_comp,ih,Functor.map_comp,assoc]

theorem iterLift_tensor (V W : PivotalPair C) (r : ℕ) :
    (iterLift (V ⊗ W) r).hom = ((iterLift V r).hom ⊗ₘ (iterLift W r).hom) ≫
      (powerTensor (rightTensorator C) r V.obj W.obj).hom := by
  induction r with
  | zero =>
    change 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  | succ r ih =>
    let D := doubleDual C
    let X := V.obj
    let Y := W.obj
    let i := (iterLift V r).hom
    let j := (iterLift W r).hom
    let t := (powerTensor (rightTensorator C) r X Y).hom
    change ((V.lift.hom ⊗ₘ W.lift.hom) ≫ (doubleDualTensor X Y).hom) ≫
        D.map (iterLift (V ⊗ W) r).hom =
      ((V.lift.hom ≫ D.map i) ⊗ₘ (W.lift.hom ≫ D.map j)) ≫
        (doubleDualTensor _ _).hom ≫ D.map t
    rw [ih,D.map_comp,← tensorHom_comp_tensorHom,assoc,assoc,
      ← assoc (doubleDualTensor X Y).hom,← doubleDualTensor_natural,assoc]

/-- A monoidal isomorphism from the identity to the r-fold double dual.
The unit and tensor components use the same recursion as the Radford crossing. -/
structure Return (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] (r : ℕ) where
  iso : 𝟭 C ≅ power (doubleDual C) r
  unit : iso.hom.app (𝟙_ C) = (iterLift (𝟙_ (PivotalPair C)) r).hom
  tensor (X Y : C) : iso.hom.app (X ⊗ Y) =
    (iso.hom.app X ⊗ₘ iso.hom.app Y) ≫ (powerTensor (rightTensorator C) r X Y).hom

variable {r : ℕ}

theorem Return.word_eq (p : Return C r) (V : PivotalPair C)
    (h : (iterLift V r).hom = p.iso.hom.app V.obj) (n : ℕ) :
    (iterLift (word V n) r).hom = p.iso.hom.app (tensorPowerObject V.obj n) := by
  induction n with
  | zero => exact p.unit.symm
  | succ n ih =>
    change (iterLift (V ⊗ word V n) r).hom = p.iso.hom.app (V.obj ⊗ tensorPowerObject V.obj n)
    rw [iterLift_tensor,h,ih,p.tensor]
    rfl

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem turns (V : PivotalPair C) (m r : ℕ)
    (f : 𝟙_ C ⟶ tensorPowerObject V.obj (m+1)) :
    ((step k V m).toLinearMap ^ ((m+1)*r)) f =
      (iterLift (𝟙_ (PivotalPair C)) r).hom ≫ (power (doubleDual C) r).map f ≫
        (iterLift (word V (m+1)) r).inv := by
  rw [pow_mul]
  induction r with
  | zero =>
    simp [iterLift,power]
    exact (comp_id f).symm
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih,full_turn]
    simp only [iterLift,power,Iso.trans_hom,Iso.trans_inv,Functor.mapIso_hom,
      Functor.mapIso_inv,Functor.comp_map,Functor.map_comp,assoc]
    rfl

/-- If the chosen component returns after r double duals, rotation has
period nr on invariant tensors of degree n. -/
theorem step_period (p : Return C r) (V : PivotalPair C)
    (h : (iterLift V r).hom = p.iso.hom.app V.obj) (m : ℕ) :
    (step k V m).toLinearMap ^ ((m+1)*r) = 1 := by
  ext f
  rw [turns,Module.End.one_apply,← p.unit,← assoc,← p.iso.hom.naturality,
    ← p.word_eq V h,assoc,Iso.hom_inv_id,comp_id]
  rfl

end CatLib.FusionCenter.PivotalPair
