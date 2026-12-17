/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Ising.Symbols
public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.Duality
public import CatLib.FusionCategory.FusionChannels.LineProduct

/-! # The braided category with Ising fusion rules -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib.Ising

/-- The three simple labels are the unit, the fermion and the spin object. -/
def channels : FusionChannels Label where
  unit := 0
  allows := fusion
  unit_left := by decide
  unit_right := by decide

/-- The normalized Hadamard change of basis supplies the three-spin associator. -/
def recoupling : channels.Recoupling ℂ where
  F := associator
  supported := associator_supported
  rows a b c d x y := by simpa [channels] using orthogonal_rows a b c d x y
  columns a b c d x y := by simpa [channels] using orthogonal_columns a b c d x y
  triangle := triangle
  pentagon a b c d e x p z t := pentagon a b c d e p x z t

/-- The complex category of spaces graded by the three Ising labels, equipped
with the Ising tensor product and recoupling maps. -/
abbrev Category := recoupling.Space

theorem channels_symmetric (a b c : Label) : channels.allows a b c = channels.allows b a c := by
  decide +revert

/-- The Ising braiding acts by the chosen sixteenth-root phases on each channel. -/
instance braidedCategory : BraidedCategory Category :=
  recoupling.braided channels_symmetric braiding (fun a b c ↦ (braiding_supported a b c).2)
    hexagon hexagon_reverse

/-- All the simple lines are self-dual, and duality extends over finite direct sums. -/
instance rigidCategory : RigidCategory Category := by
  apply recoupling.rigid
  · intro a
    exact (selfDual a a).trans (by simp)
  · intro a
    change associator a a a a 0 0 ≠ 0
    rw [vacuumEntry]
    split <;> simp [hadamard_ne_zero]

/-- The homogeneous lines give all the simple objects of this complex fusion category. -/
theorem fusionCategory : IsFusionCategory ℂ Category := inferInstance

/-! ## Tensor products of the simple objects -/

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The fermion simple object `ψ`. -/
abbrev fermion : Category := GradedVec.line ℂ (1 : Label)

/-- The spin simple object `σ`. -/
abbrev spin : Category := GradedVec.line ℂ (2 : Label)

instance : Simple fermion := GradedVec.simple_line ℂ (1 : Label)
instance : Simple spin := GradedVec.simple_line ℂ (2 : Label)

/-- The fermion has order two, `ψ ⊗ ψ ≅ 𝟙`. -/
def fermionTensorFermion : fermion ⊗ fermion ≅ 𝟙_ Category :=
  channels.lineTensorIsoOfUnique (k := ℂ) 1 1 0 (by decide)

/-- Tensoring with the fermion fixes the spin line, `ψ ⊗ σ ≅ σ`. -/
def fermionTensorSpin : fermion ⊗ spin ≅ spin :=
  channels.lineTensorIsoOfUnique (k := ℂ) 1 2 2 (by decide)

/-- The two summands of the spin square are `σ ⊗ σ ≅ 𝟙 ⊞ ψ`. -/
def spinTensorSpin : spin ⊗ spin ≅ 𝟙_ Category ⊞ fermion :=
  channels.lineTensorIsoBiprod (k := ℂ) 2 2 0 1 (by decide) (by decide)

end CatLib.Ising
