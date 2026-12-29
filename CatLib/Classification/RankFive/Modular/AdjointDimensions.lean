/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:23:29 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.Models.RankFive.Verification
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.FusionCategory.Dimension.IntrinsicBasic
import Mathlib.Tactic.LinearCombination

/-! # The spherical dimensions of an adjoint A₂ categorification

The dimension equations use no braiding. The intrinsic dimension recovers
the dimension of either member of the dual pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev rule := RankFive.table .adjointSU3Level4

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)

include h

theorem multiplicity (i j : Fin 5) :
    fusionMultiplicity ℂ (e i).rep (e 3).rep (e j).rep = rule i 3 j :=
  congrFun (congrFun (congrFun h i) 3) j

theorem unit : e 0 = fusionUnitClass ℂ :=
  ((RankFive.table_laws _).simple_labels ℂ e h).1

theorem dual : e 4 = fusionDualClass ℂ (e 3) :=
  ((RankFive.table_laws _).simple_labels ℂ e h).2 3

variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "d" => pivotalDimension ℂ p

theorem pivotal_unit : d (e 0).rep = 1 := by
  rw [unit h]
  exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)

theorem pivotal_character (i j : Fin 5) :
    d (e i).rep * d (e j).rep = ∑ a, (rule i j a : ℂ) * d (e a).rep := by
  let := Fintype.ofEquiv (Fin 5) e
  rw [← h,← pivotalDimension_tensor,pivotalDimension_sum_simples,← e.sum_comp]
  rfl

include hs

theorem pivotal_four : d (e 4).rep = d (e 3).rep := by
  rw [dual h]
  let := simple_rightDual ℂ (e 3).rep
  exact (congrArg _ (pivotalDimension_iso p (SimpleClass.repOfIso ((e 3).repᘁ : C)))).trans
    (congrArg _ (hs (e 3).rep).symm)

theorem pivotal_dimensions :
    d (e 1).rep = d (e 3).rep ^ 2 - 1 ∧ d (e 2).rep = d (e 3).rep ^ 2 - d (e 3).rep ∧
    d (e 3).rep ^ 3 - 2 * d (e 3).rep ^ 2 - d (e 3).rep + 1 = 0 := by
  have a := pivotal_character h p 3 4
  have b := pivotal_character h p 3 3
  have c := pivotal_character h p 2 3
  rw [Fin.sum_univ_five] at a b c
  norm_num [rule, RankFive.table, RankFive.entries, pivotal_four h p hs, pivotal_unit h p] at a b c
  refine ⟨by linear_combination -a, by linear_combination -b, ?_⟩
  linear_combination d (e 3).rep * b + c - a

theorem pivotal_ne : d (e 3).rep ≠ 0 ∧ d (e 3).rep ≠ 1 ∧ d (e 3).rep ≠ -1 := by
  have c := (pivotal_dimensions h p hs).2.2
  refine ⟨?_,?_,?_⟩ <;> intro z <;> rw [z] at c <;> norm_num at c

theorem pivotal_global : TensorCategory.globalDim ℂ C = 7 * d (e 3).rep ^ 2 := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨a,b,c⟩ := pivotal_dimensions h p hs
  rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ),intrinsic_eq_spherical _ p hs,
    ← e.sum_comp,Fin.sum_univ_five]
  change d (e 0).rep ^ 2 + d (e 1).rep ^ 2 + d (e 2).rep ^ 2 + d (e 3).rep ^ 2 +
    d (e 4).rep ^ 2 = _
  rw [a,b,pivotal_four h p hs,pivotal_unit h p]
  linear_combination (2 * d (e 3).rep + 2) * c

end CatLib.AdjointThreeFour
