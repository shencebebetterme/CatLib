/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:27:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointDimensions
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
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

section

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable k e = rule) (r : RibbonStructure C)
local notation "w" => Vafa.twistUnit k r
include h

/-- The complete twist spectrum over an arbitrary algebraically closed field. -/
theorem unit_phases :
    w (e 3) ^ 7 = 1 ∧ ∀ i, w (e i) = w (e 3) ^ degree i := by
  let := Fintype.ofEquiv (Fin 5) e
  have v := Vafa.category_equations k r e
  rw [h] at v
  obtain ⟨u,g⟩ := (RankFive.table_laws _).simple_labels k e h
  have y : w (e 4) = w (e 3) := by
    rw [show e 4 = fusionDualClass k (e 3) from g 3,Vafa.twistUnit_dual]
  obtain ⟨p,a,b⟩ := vafa v y
  refine ⟨p, fun i => ?_⟩
  fin_cases i
  · change w (e 0) = _ ^ 0
    rw [pow_zero,show e 0 = fusionUnitClass k from u]
    exact Units.ext (twistScalar_vacuum_over k r)
  · exact b
  · change w (e 2) = _ ^ 6
    apply mul_right_cancel (b := w (e 3))
    rw [← pow_succ]
    exact a.trans p.symm
  · exact (pow_one _).symm
  · exact y.trans (pow_one _).symm

theorem phases_over : twistScalar k r (e 3) ^ 7 = 1 ∧
    ∀ i, twistScalar k r (e i) = twistScalar k r (e 3) ^ degree i := by
  obtain ⟨p,q⟩ := unit_phases k h r
  exact ⟨congrArg (fun z : kˣ => (z : k)) p, fun i => congrArg (fun z : kˣ => (z : k)) (q i)⟩

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)

include h

variable [BraidedCategory C] (r : RibbonStructure C)

local notation "t" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimensionOver ℂ r

theorem twist_four : t (e 4) = t (e 3) := by
  rw [dual h, ribbonTwist_dual_over]

theorem dim_four : d (e 4) = d (e 3) := pivotal_four h _ r.isSpherical

/-- The common seventh-power bound and the complete list of twists. -/
theorem phases : t (e 3) ^ 7 = 1 ∧ ∀ i, t (e i) = t (e 3) ^ degree i :=
  phases_over ℂ h r

theorem dimension_character (i j : Fin 5) :
    d (e i) * d (e j) = ∑ a, (rule i j a : ℂ) * d (e a) :=
  pivotal_character h r.toBraidingTwist.toPivotal i j

/-- The two remaining nontrivial dimensions and the cubic for the dual pair. -/
theorem dimensions :
    d (e 1) = d (e 3) ^ 2 - 1 ∧ d (e 2) = d (e 3) ^ 2 - d (e 3) ∧
    d (e 3) ^ 3 - 2 * d (e 3) ^ 2 - d (e 3) + 1 = 0 :=
  pivotal_dimensions h _ r.isSpherical

end CatLib.AdjointThreeFour
