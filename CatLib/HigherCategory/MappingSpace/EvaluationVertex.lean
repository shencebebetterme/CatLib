/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

@[expose] public section
/-! # Evaluation of maps at a vertex -/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace CatLib.FusionCategory

variable {S S' P Q : SSet.{u}}

/-- Evaluation of maps at a vertex of their source. -/
noncomputable abbrev evalVertex (p : P _⦋0⦌) (S : SSet.{u}) : (ihom P).obj S ⟶ S :=
  lift (SSet.const p) (𝟙 _) ≫ (ihom.ev P).app S

/-- Restriction followed by evaluation is evaluation at the image. -/
theorem pre_evalVertex (g : P ⟶ Q) (p : P _⦋0⦌) (S : SSet.{u}) :
    (MonoidalClosed.pre g).app S ≫ evalVertex p S = evalVertex (g.app _ p) S := by
  rw [evalVertex, evalVertex, CartesianMonoidalCategory.comp_lift_assoc, Category.comp_id,
    SSet.comp_const, show lift (SSet.const p) ((MonoidalClosed.pre g).app S) =
      lift (SSet.const p) (𝟙 _) ≫ P ◁ (MonoidalClosed.pre g).app S by simp, Category.assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]

end CatLib.FusionCategory
