/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:20:21 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import CatLib.Models.GradedHilbert.Banach
public import Mathlib.Analysis.Matrix.Order

/-! # The C*-category of graded Hilbert spaces

Each homogeneous block has its operator norm. Finite products of these blocks
are complete, and the positive square root in each endomorphism block gives
categorical positivity for arbitrary rectangular morphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped NNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace CatLib.GradedHilbert

instance instDaggerCategory (I : Type) : DaggerCategory (GradedHilbert I) where
  dagger := GradedHilbert.dagger
  dagger_id := GradedHilbert.dagger_id
  dagger_comp := GradedHilbert.dagger_comp
  dagger_dagger := GradedHilbert.dagger_dagger

/-- Positivity in the endomorphism algebra, expressed as a Hermitian square. -/
theorem comp_dagger_positive {I : Type} {X Y : GradedHilbert I} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g := by
  classical
  choose b hb using fun i =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      ((comp_dagger_posSemidef f i).nonneg)
  let g := (blockEquiv X X).symm b
  refine ⟨g, block_ext fun i => ?_⟩
  have entry : block g i = b i := congrFun ((blockEquiv X X).apply_symm_apply b) i
  rw [hb i, block_comp, block_dagger, entry]
  rfl

/-- Finite families of Hilbert spaces form a complex C*-category. -/
noncomputable instance instCStarCategory (I : Type) [Finite I] : CStarCategory (GradedHilbert I) := by
  classical
  letI := Fintype.ofFinite I
  have norm_eq {X Y : GradedHilbert I} (f : X ⟶ Y) : ‖f‖ = (opNorm f : ℝ) :=
    congrArg ((↑) : ℝ≥0 → ℝ) (nnnorm_eq_opNorm f)
  refine
    { toDaggerCategory := instDaggerCategory I
      dagger_add := GradedHilbert.dagger_add
      dagger_smul := GradedHilbert.dagger_smul
      homNorm := fun X Y => inferInstanceAs (Norm (X ⟶ Y))
      normCore := fun X Y =>
        { norm_nonneg := norm_nonneg
          norm_smul := norm_smul
          norm_triangle := norm_add_le
          norm_eq_zero_iff := fun _ => norm_eq_zero }
      complete := ?_
      norm_comp_le := ?_
      norm_comp_dagger := ?_
      comp_dagger_positive := GradedHilbert.comp_dagger_positive }
  · intro X Y
    let core : NormedSpace.Core ℂ (X ⟶ Y) :=
      ⟨⟨norm_nonneg, norm_smul, norm_add_le⟩, fun _ => norm_eq_zero⟩
    let := NormedAddCommGroup.ofCore core
    let := NormedSpace.ofCore core
    exact FiniteDimensional.complete ℂ (X ⟶ Y)
  · intro X Y Z f g
    change ‖f ≫ g‖ ≤ ‖f‖ * ‖g‖
    rw [norm_eq, norm_eq, norm_eq, mul_comm]
    exact NNReal.coe_le_coe.mpr (opNorm_comp_le f g)
  · intro X Y f
    change ‖f ≫ GradedHilbert.dagger f‖ = ‖f‖ ^ 2
    rw [norm_eq, norm_eq, opNorm_comp_dagger, NNReal.coe_pow]

end CatLib.GradedHilbert
