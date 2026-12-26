/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Semisimple.Basic
public import CatLib.TensorCategory.PartialTrace
public import CatLib.TensorCategory.TensorPower
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
open CatLib (tensorPowerObject tensorPowerShift tensorPowerSplit)
/-! # Generalized Frobenius–Schur indicators -/

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation of the morphisms `X ⟶ V^⊗n` that takes the first tensor factor to the last
place: add a strand `V` behind `X`, let it cross to the front by the inverse half-braiding, and
close up the leading factor `V` on the left. For `n = 0` it puts a loop `V` around `X`. -/
def rotateForward (X : DrinfeldCenter C) (V : C) (n : ℕ) :
    Module.End k (X.1 ⟶ tensorPowerObject V n) where
  toFun f := leftPartialTrace V ((X.2.β V).inv ≫ f ▷ V ≫ (tensorPowerShift V n).hom)
  map_add' f g := by
    rcases X with ⟨x, b⟩
    change x ⟶ tensorPowerObject V n at f g
    simp [leftPartialTrace, Preadditive.add_comp, Preadditive.comp_add,
      CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]
  map_smul' r f := by
    rcases X with ⟨x, b⟩
    change x ⟶ tensorPowerObject V n at f
    simp [leftPartialTrace, Preadditive.add_comp, Preadditive.comp_add,
      CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]

/-- The rotation of the morphisms `X ⟶ V^⊗n` in the other direction, which takes the last tensor
factor to the first place by the half-braiding and the right closure. -/
def rotateBackward (X : DrinfeldCenter C) (V : C) (n : ℕ) :
    Module.End k (X.1 ⟶ tensorPowerObject V n) where
  toFun f := rightPartialTrace V ((X.2.β V).hom ≫ V ◁ f ≫ (tensorPowerShift V n).inv)
  map_add' f g := by
    rcases X with ⟨x, b⟩
    change x ⟶ tensorPowerObject V n at f g
    simp [rightPartialTrace, Preadditive.add_comp, Preadditive.comp_add,
      CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]
  map_smul' r f := by
    rcases X with ⟨x, b⟩
    change x ⟶ tensorPowerObject V n at f
    simp [rightPartialTrace, Preadditive.add_comp, Preadditive.comp_add,
      CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]

/-- Rotation by `l` steps: forwards for `l ≥ 0`, backwards for `l < 0`. -/
def rotationPow (X : DrinfeldCenter C) (V : C) (n : ℕ) :
    ℤ → Module.End k (X.1 ⟶ tensorPowerObject V n)
  | (j : ℕ) => rotateForward k X V n ^ j
  | Int.negSucc j => rotateBackward k X V n ^ (j + 1)

end CatLib.FusionCategory
