/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:24:07 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Numbering
public import CatLib.Classification.RankFour.DimensionOrbit
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
import Mathlib.Tactic.LinearCombination

/-! # The intrinsic dimension and the trivalent vacuum of 2D2

The two noninvertible simples have the same squared norm. The rank-four
dimension dichotomy rules out the complementary integer four, so their
squared norm is not one. This excludes cancellation of the two terms
in the vacuum identity without a pseudo-unitarity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

open FusionCenter ModelDimension
local notation "L" => Model.evenPart2D2.table_laws
local notation "T" => Model.evenPart2D2.table

variable {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
local notation "A₀" => SimpleClass.rep (e 1)
local notation "Y₀" => SimpleClass.rep (e 3)
local notation "E" => TensorCategory.globalDim ℂ C
include h

theorem global_ne_four : E ≠ 4 := by
  intro bad
  have t := Model.dimension_root (by decide : Model.evenPart2D2 ≠ .fibonacciSquared)
    (FusionTable.Realization.ofTable ℂ L C e h)
  change Polynomial.aeval E (principal .evenPart2D2) = 0 at t
  simp only [principal,quadratic,map_add,map_pow,map_mul,map_neg,Polynomial.aeval_X,Polynomial.aeval_C] at t
  norm_num [bad] at t

theorem global_formula (p : PivotalStructure C) :
    E = 2 + 2 * pivotalDimension ℂ p Y₀ ^ 2 := by
  let := Fintype.ofEquiv _ e
  let d := pivotalDimension ℂ p
  have v {X Z : C} (e : X ≅ Z) : d X = d Z :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p e)
  have u : d (e 0).rep = 1 := (v ((L).unitRepIso ℂ e h)).trans (pivotalDimension_unit p)
  have a : d A₀ * d A₀ = 1 := by
    exact (pivotalDimension_tensor ℂ p _ _).symm.trans
      ((v (line_square h).some.symm).trans (pivotalDimension_unit p))
  have b : d (e 2).rep = d A₀ * d Y₀ :=
    (v (mixed_simple h).some.symm).trans (pivotalDimension_tensor ℂ p _ _)
  have q : ∀ i, d ((e i).repᘁ : C) = d (e i).rep := fun i =>
    v (rightDualIso (HasRightDual.exact (X := (e i).rep)) ((L).selfPairing ℂ e h i rfl))
  rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ),
    categoricalDimOfIso_eq_pivotal_sum ℂ p,← e.sum_comp]
  change ∑ i, d (e i).rep * d ((e i).repᘁ : C) = 2 + 2 * d Y₀ ^ 2
  simp_rw [q]
  rw [Fin.sum_univ_four,u,a,b,mul_mul_mul_comm (d A₀),a]
  ring

theorem vacuum_dimension {S : Splitting A₀ Y₀} {M : Matrices} (w : S.diagram.Realizes M) :
    (E - 2) * (M.C * M.C) = 2 := by
  obtain ⟨p,_⟩ := spherical_of_rank_four ((Nat.card_congr e.symm).trans (Nat.card_fin 4))
  have d := S.squared_vacuum w ((L).selfPairing ℂ e h 3 rfl) p
  rw [global_formula h p]
  linear_combination 2 * d

theorem vacuum_nonzero {S : Splitting A₀ Y₀} {M : Matrices} (w : S.diagram.Realizes M) :
    M.C ≠ 0 ∧ M.C * M.C ≠ 1 := by
  have a := vacuum_dimension h w
  constructor
  · intro n
    norm_num [n] at a
  intro n
  apply global_ne_four h
  rw [n,mul_one] at a
  linear_combination a

end CatLib.RankFour.TwoDTwo
