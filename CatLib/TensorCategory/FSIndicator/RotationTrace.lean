/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
public import CatLib.TensorCategory.Center.Semisimple.Semisimple
public import CatLib.TensorCategory.FSIndicator.Rotation
public import CatLib.TensorCategory.Rigidity.DualBases
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Traces of the rotations behind the generalized indicators -/

open CategoryTheory MonoidalCategory Module Polynomial

namespace CatLib.FusionCategory

universe w v u

namespace FSRotation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A forward step is natural in the object of the centre. -/
theorem rotateForward_naturality {X Y : Center C} (f : X ⟶ Y) (V : C) (n : ℕ)
    (g : Y.1 ⟶ tensorPowerObject V n) :
    rotateForward k X V n (f.f ≫ g) = f.f ≫ rotateForward k Y V n g := by
  have hb : (X.2.β V).inv ≫ f.f ▷ V = V ◁ f.f ≫ (Y.2.β V).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact f.comm V
  change leftPartialTrace V _ = f.f ≫ leftPartialTrace V _
  refine Eq.trans (congrArg (leftPartialTrace V) ?_) ((leftPartialTrace_naturality f.f
    ((Y.2.β V).inv ≫ g ▷ V ≫ (tensorPowerShift V n).hom) (𝟙 _)).trans
      (congrArg (f.f ≫ ·) (Category.comp_id _)))
  erw [comp_whiskerRight_assoc, reassoc_of% hb]
  simp

/-- A backward step is natural in the object of the centre. -/
theorem rotateBackward_naturality {X Y : Center C} (f : X ⟶ Y) (V : C) (n : ℕ)
    (g : Y.1 ⟶ tensorPowerObject V n) :
    rotateBackward k X V n (f.f ≫ g) = f.f ≫ rotateBackward k Y V n g := by
  change rightPartialTrace V _ = f.f ≫ rightPartialTrace V _
  refine Eq.trans (congrArg (rightPartialTrace V) ?_) ((rightPartialTrace_naturality f.f
    ((Y.2.β V).hom ≫ V ◁ g ≫ (tensorPowerShift V n).inv) (𝟙 _)).trans
      (congrArg (f.f ≫ ·) (Category.comp_id _)))
  erw [MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% (f.comm V)]
  simp

/-- A rotation by any number of steps is natural in the object of the centre. -/
theorem rotationPow_naturality {X Y : Center C} (f : X ⟶ Y) (V : C) (n : ℕ) (l : ℤ)
    (g : Y.1 ⟶ tensorPowerObject V n) :
    rotationPow k X V n l (f.f ≫ g) = f.f ≫ rotationPow k Y V n l g := by
  rcases l with j | j
  · simp only [rotationPow]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact rotateForward_naturality k f V n _
  · simp only [rotationPow]
    induction j with
    | zero => simpa using rotateBackward_naturality k f V n g
    | succ j ih =>
      rw [pow_succ', pow_succ' (rotateBackward k Y V n), Module.End.mul_apply,
        Module.End.mul_apply, ih]
      exact rotateBackward_naturality k f V n _

variable {k}

end FSRotation

end CatLib.FusionCategory
