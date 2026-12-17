/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:00:04 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.BlockGram
public import CatLib.FusionCategory.ModularHeight.Branch
public import CatLib.TensorCategory.Module.ModuleBaseChange

/-! # The branching relation after restriction to a subalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory

/-- After restriction to any connected étale subalgebra, the Gram matrix
of the three branches commutes with a matrix with nonzero vacuum column. -/
def SubalgebraGram {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (R : C) [MonObj R] (P : Fin 3 → LocalModules R) : Prop :=
  ∀ (T : C) [MonObj T] (hT : IsConnectedEtaleAlgebraObject ℂ T)
    (i : T ⟶ R) [IsMonHom i] [Mono i],
    letI := RightModules.fusion ℂ T hT
    let Q := fun j => (RightModules.restrictScalars i).obj (P j).obj
    ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S * gram Q = gram Q * S ∧ ∀ j, S j 0 ≠ 0

end CatLib.ModularHeight
