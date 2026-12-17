/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Fibonacci.Coherence
public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.Duality
public import CatLib.FusionCategory.FusionChannels.LineProduct

/-! # The braided category with Fibonacci fusion rules -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib.Fibonacci
open Label

/-- The unit is the vacuum, and the two channels of `τ ⊗ τ` are the vacuum and `τ`. -/
def channels : FusionChannels Label where
  unit := vacuum
  allows := allowed
  unit_left a c := by cases a <;> cases c <;> rfl
  unit_right a c := by cases a <;> cases c <;> rfl

/-- The orthogonal Fibonacci recoupling matrix, with its checked pentagon. -/
def recoupling : channels.Recoupling ℂ where
  F := F
  supported a b c d x y h := by
    change (allowed a b x && allowed x c d && allowed b c y && allowed a y d) = true
    by_contra hn
    exact h (by simp [F, hn])
  rows := orthogonal_rows
  columns := orthogonal_columns
  triangle := tensorUnit_associator
  pentagon := pentagon

/-- Finite-dimensional complex spaces graded by the vacuum and `τ`,
with tensor product and associator determined by the Fibonacci symbols. -/
abbrev Category := recoupling.Space

theorem channels_symmetric (a b c : Label) : channels.allows a b c = channels.allows b a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem R_ne_zero (a b c : Label) (h : channels.allows a b c) : R a b c ≠ 0 := by
  change allowed a b c = true at h
  cases a <;> cases b <;> cases c <;> simp_all [R, braiding, allowed, q_ne_zero]

/-- The braiding with phases `exp(-4πi/5)` and `exp(3πi/5)` on the two
channels of `τ ⊗ τ`. -/
instance braidedCategory : BraidedCategory Category :=
  recoupling.braided channels_symmetric R R_ne_zero hexagon_forward hexagon_reverse

/-- All the simple lines are self-dual, and duality extends over finite direct sums. -/
instance rigidCategory : RigidCategory Category := by
  apply recoupling.rigid
  · intro a
    cases a <;> rfl
  · exact F_vacuum_ne_zero

/-- The homogeneous lines give all the simple objects of this complex fusion category. -/
theorem fusionCategory : IsFusionCategory ℂ Category := inferInstance

/-! ## Tensor products of the simple objects -/

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The nontrivial simple Fibonacci object. -/
abbrev tauLine : Category := GradedVec.line ℂ tau

/-- The Fibonacci fusion rule as an isomorphism of objects. Its two projections
pick out the vacuum and `τ` channels of the tensor square. -/
def tauTensorTau : tauLine ⊗ tauLine ≅ (𝟙_ Category) ⊞ tauLine :=
  channels.lineTensorIsoBiprod tau tau vacuum tau (by decide) (by
    intro c
    cases c <;> decide)

end CatLib.Fibonacci
