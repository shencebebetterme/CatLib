/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedHilbert.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The Banach and positivity axioms of the finite matrix category -/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
namespace CatLib.GradedHilbert

variable {I : Type} [Fintype I] (X Y : GradedHilbert I)
local instance (W : GradedHilbert I) (a : I) : DecidableEq (W.index a) := Classical.decEq _

/-- Hom spaces have the maximum of the rectangular block operator norms. -/
instance : NormedAddCommGroup (X ⟶ Y) :=
  NormedAddCommGroup.induced _ _ (blockEquiv X Y) (blockEquiv X Y).injective

instance : NormedSpace ℂ (X ⟶ Y) := NormedSpace.induced ℂ _ _ (blockEquiv X Y)

instance : FiniteDimensional ℂ (X ⟶ Y) :=
  Module.Finite.of_surjective (blockEquiv X Y).symm.toLinearMap (blockEquiv X Y).symm.surjective

instance : CompleteSpace (X ⟶ Y) := FiniteDimensional.complete ℂ _

variable {X Y}

theorem nnnorm_eq_opNorm (f : X ⟶ Y) : ‖f‖₊ = opNorm f := rfl

omit [Fintype I] in
/-- Each homogeneous block of f followed by its adjoint is positive semidefinite. -/
theorem comp_dagger_posSemidef (f : X ⟶ Y) (a : I) : (block (f ≫ dagger f) a).PosSemidef := by
  rw [block_comp, block_dagger]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end CatLib.GradedHilbert
