/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:27:16 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.Models.RankFive.Verification
public import CatLib.Modular.RibbonIndicator
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # The twists and dimensions of the adjoint A₂ rule at level four

Three Vafa equations recover the entire twist from the value on
either member of the dual pair. The dimension character is determined
by the dimension of the same simple. These statements hold before
imposing nondegeneracy or positivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev rule := RankFive.table .adjointSU3Level4

/-- Exponents relative to the twist of the non-self-dual pair. -/
def degree : Fin 5 → ℕ := ![0,4,6,1,1]

/-- The calculation works in the group of units over any field. -/
theorem vafa {G : Type*} [CommGroup G] {w : Fin 5 → G}
    (v : Vafa.Equations rule w) (b : w 4 = w 3) :
    w 3 ^ 7 = 1 ∧ w 2 * w 3 = 1 ∧ w 1 = w 3 ^ 4 := by
  have A := v 1 2 3 4
  have B := v 1 1 2 3
  have D := v 1 2 2 2
  rw [Fin.sum_univ_five,Fin.prod_univ_five] at A B D
  change (w 1 * w 2 * w 3 * w 4)^2 =
    w 0^0 * w 1^2 * w 2^1 * w 3^2 * w 4^1 at A
  change (w 1 * w 1 * w 2 * w 3)^3 =
    w 0^0 * w 1^4 * w 2^2 * w 3^2 * w 4^1 at B
  change (w 1 * w 2 * w 2 * w 2)^2 =
    w 0^0 * w 1^3 * w 2^3 * w 3^0 * w 4^0 at D
  rw [b] at A B
  have a : w 2 * w 3 = 1 := by
    apply mul_right_cancel (b := w 1^2 * w 2 * w 3^3)
    simpa only [pow_zero, pow_one, one_mul, mul_pow, pow_succ, mul_one,
      mul_assoc, mul_left_comm, mul_comm] using A
  have c : w 1 ^ 2 * w 2 = 1 := by
    apply mul_right_cancel (b := w 1^4 * w 2^2 * w 3^3)
    simpa only [pow_zero, pow_one, one_mul, mul_pow, pow_succ, mul_one,
      mul_assoc, mul_left_comm, mul_comm] using B
  have d : w 2 ^ 3 = w 1 := by
    apply mul_right_cancel (b := w 1^2 * w 2^3)
    simpa only [pow_zero, pow_one, one_mul, mul_pow, pow_succ, mul_one,
      mul_assoc, mul_left_comm, mul_comm] using D
  have e : w 2 ^ 7 = 1 := by rw [← d,← pow_mul,← pow_succ] at c; exact c
  have f : w 3 ^ 7 = 1 := by
    have h := congrArg (· ^ 7) a
    rwa [mul_pow,e,one_mul,one_pow] at h
  refine ⟨f,a,mul_right_cancel (b := w 3 ^ 3) ?_⟩
  rw [← d, ← mul_pow, a, one_pow, ← pow_add]
  exact f.symm

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)

include h

theorem unit : e 0 = fusionUnitClass ℂ :=
  ((RankFive.table_laws _).simple_labels ℂ e h).1

theorem dual : e 4 = fusionDualClass ℂ (e 3) :=
  ((RankFive.table_laws _).simple_labels ℂ e h).2 3

variable [BraidedCategory C] (r : RibbonStructure C)

local notation "t" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimensionOver ℂ r

theorem twist_four : t (e 4) = t (e 3) := by
  rw [dual h, ribbonTwist_dual_over]

theorem dim_four : d (e 4) = d (e 3) := by
  rw [dual h, ribbonSimpleDimension_dual_over]

/-- The common seventh-power bound and the complete list of twists. -/
theorem phases : t (e 3) ^ 7 = 1 ∧ ∀ i, t (e i) = t (e 3) ^ degree i := by
  let := Fintype.ofEquiv (Fin 5) e
  have v := Vafa.category_equations ℂ r e
  rw [h] at v
  obtain ⟨p,a,b⟩ := vafa v (by
    rw [dual h, Vafa.twistUnit_dual])
  let w := fun i => Vafa.twistUnit ℂ r (e i)
  have x : w 2 = w 3 ^ 6 := by
    apply mul_right_cancel (b := w 3)
    rw [← pow_succ]
    exact a.trans p.symm
  have cast {a b : ℂˣ} (eq : a = b) := congrArg (fun z : ℂˣ => (z : ℂ)) eq
  refine ⟨cast p, fun i => ?_⟩
  fin_cases i
  · change t (e 0) = _ ^ 0
    rw [pow_zero, unit h, twistScalar_vacuum_over]
  · exact cast b
  · exact cast x
  · exact (pow_one _).symm
  · exact (twist_four h r).trans (pow_one _).symm

theorem dimension_character (i j : Fin 5) :
    d (e i) * d (e j) = ∑ a, (rule i j a : ℂ) * d (e a) := by
  let := Fintype.ofEquiv (Fin 5) e
  rw [← h,ribbonSimpleDimension_mul_over,← e.sum_comp]
  rfl

/-- The two remaining nontrivial dimensions and the cubic for the dual pair. -/
theorem dimensions :
    d (e 1) = d (e 3) ^ 2 - 1 ∧ d (e 2) = d (e 3) ^ 2 - d (e 3) ∧
    d (e 3) ^ 3 - 2 * d (e 3) ^ 2 - d (e 3) + 1 = 0 := by
  have a := dimension_character h r 3 4
  have b := dimension_character h r 3 3
  have c := dimension_character h r 2 3
  rw [Fin.sum_univ_five] at a b c
  have z : d (e 0) = 1 := by rw [unit h, ribbonDimension_vacuum_over]
  norm_num [rule, RankFive.table, RankFive.entries, dim_four h r, z] at a b c
  refine ⟨by linear_combination -a, by linear_combination -b, ?_⟩
  linear_combination d (e 3) * b + c - a

end CatLib.AdjointThreeFour
