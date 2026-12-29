/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:36 +08:00
-/
module

public import CatLib.Models.IzumiXu.Unitary
public import CatLib.Models.RankFour.Invariants
public import CatLib.Models.RankFour.Dimensions
public import CatLib.Models.RankFour.Unitary

/-! # The two C₃ rows in the rank-four catalogue

The basis order is 1, X, g, g². Both rows are realized by unitary
fusion categories. The multiplicity-six category attains the sharp
rank-four bound on the global Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open FusionTable RankFour CategoryTheory

def row : Branch → Model
  | .three => .nearGroupC3Three
  | .six => .nearGroupC3Six

def ordering : Equiv.Perm Label where
  toFun := ![0,3,1,2]
  invFun := ![0,2,3,1]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

variable (s : Branch)

theorem catalog : categoryTable ℂ (ordering.trans (labels s)) = (row s).table := by
  funext a b c
  change categoryTable ℂ (labels s) (ordering a) (ordering b) (ordering c) = _
  rw [table]
  revert a b c
  cases s <;> decide +kernel

def realization : Realization.{1,0} ℂ (row s).table_laws :=
  .ofTable ℂ _ (Category s) _ (catalog s)

theorem represents : (row s).Represents (Category s) := ⟨(realization s).identification⟩

theorem unitary_represents : (row s).Represents (unitaryModel s).Category :=
  (represents s).unitary _

theorem extremal :
    fusionGlobalFPDim (C := Category .six) ℂ = 24 + 12 * Real.sqrt 3 := by
  rw [(represents .six).globalFPDim_eq]
  exact ((row .six).spectral_dimension_bound.2).mpr rfl

end CatLib.IzumiXu
