/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:00:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitTraceLattice
public import CatLib.FusionCategory.Frobenius.BranchNorms
public import CatLib.FusionCategory.Frobenius.LocalNilpotence

/-! # Simultaneous restrictions on a possible failure of Theorem 1.1

One set of simple labels must survive all the tests simultaneously.
Every terminal orbit must meet it, including orbits other than the
one containing the proposed counterexample. Each test on the set uses
only integer coefficients, labels, and closed supports.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter IntrinsicSphericalization BalancedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Tower
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "d" => IntrinsicSphericalization.simpleDimension C

/-- Necessary conditions, with no arithmetic test on the unknown quotient. -/
structure ObstructionSet (n : ℕ) (x : I) (V : Set I) : Prop where
  outside : x ∉ V
  unit : fusionUnitClass ℂ ∈ V
  dual : ∀ i, fusionDualClass ℂ i ∈ V ↔ i ∈ V
  closed : ¬ Crosses C V
  singles : ∀ i ∈ V, Pi.single i (1 : ℤ) ∉ relations C V
  branch : ∃ a ∈ V, Branch C x a
  meets : ∀ y, ∃ j ∈ piece C n y, j ∈ V
  orbits : ∀ y, traceVector C (piece C n y) ∉ relations C V
  subcategories : ∀ S : ClosedSimpleClasses ℂ C, traceVector C {i | S.mem i} ∉ relations C V

variable {C} (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)

theorem obstruction_of_failure (n : ℕ)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ObstructionSet C n x (bad C x) := by
  have miss : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s / d x) := by
    intro h
    apply fail
    rw [norm_eq C s,← div_pow]
    exact h.pow 2
  refine ⟨?_,?_,?_,no_crossing C x,?_,?_,?_,fun y h => miss (of_orbit_trace C s x n y h),
    fun S h => miss (of_subcategory_trace C s x S h)⟩
  · intro h
    apply h
    rw [div_self ((signed_weights C).nonzero x)]
    exact isIntegral_one
  · intro h
    apply miss
    rw [simpleDimension_unit] at h
    simpa only [← mul_div_assoc,mul_one] using (intrinsicDimension_isIntegral s).mul h
  · intro i
    simp only [bad,Set.mem_ofPred_eq,simpleDimension_dual]
  · intro i hi mem
    have g := evaluate_relation C x mem
    rw [evaluate_single] at g
    exact hi g
  · by_contra h
    apply fail
    apply global_of_branches s x
    intro a ha
    exact (isIntegral_intCast _).mul (by
      by_contra g
      exact h ⟨a,g,ha⟩)
  · intro y
    by_contra h
    apply miss
    obtain ⟨m,e⟩ := global_eq C s n y
    rw [e,mul_div_assoc]
    apply (isIntegral_natCast m).mul
    rw [weight,mass,Finset.sum_div]
    apply IsIntegral.sum
    intro j hj
    have g : IsIntegral ℤ (d j / d x) := by
      by_contra ne
      exact h ⟨j,(Finset.mem_filter.mp hj).2,ne⟩
    rw [sq,mul_div_assoc]
    exact (dim_integral C j).mul g

theorem bad_ne_norm {y : I} (hy : y ∈ bad C x) :
    squaredNormOfIso ℂ (s y) ≠ squaredNormOfIso ℂ (s x) := by
  intro e
  rw [norm_eq C s,norm_eq C s] at e
  apply hy
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [div_pow,e,div_self (pow_ne_zero _ ((signed_weights C).nonzero x))]
  exact isIntegral_one

end Tower

open Tower LocalChain
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A purely discrete sufficient criterion involving the signed table. -/
theorem divisibility_of_no_obstruction {n : ℕ}
    (h : ∀ (x : SimpleClass C) (V : Set (SimpleClass C)), ¬ ObstructionSet C n x V) :
    Divisibility C := by
  intro s X _ u
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s (SimpleClass.of X)) u]
  by_contra fail
  exact h _ _ (obstruction_of_failure s _ n fail)

/-- Restrict the two-orbit test to the common remaining cases of
local nilpotence, scalar actors, signed elimination and the trace tests. -/
theorem divisibility_of_terminal_tests
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (test : ∀ n, Stable C n → ∀ x : SimpleClass C, ¬ NilpotentSide x.rep →
      ∀ V, ObstructionSet C n x V →
      (∃ y ∈ piece C n x, y ∈ V ∧ squaredNormOfIso ℂ (s y) ≠ squaredNormOfIso ℂ (s x)) →
      IsIntegral ℤ (weight C n (fusionUnitClass ℂ) * weight C n x / squaredNormOfIso ℂ (s x))) :
    Divisibility C := by
  intro t X _ u
  let x := SimpleClass.of X
  rw [categoricalDimOfIso_independent ℂ t s,← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  by_cases nil : NilpotentSide x.rep
  · rw [sq,mul_div_assoc]
    exact (intrinsicDimension_isIntegral s).mul (global_div_norm_of_nilpotent_side x.rep nil s (s x))
  obtain ⟨n,hn⟩ := exists_stable C
  by_contra fail
  have h := obstruction_of_failure s x n fail
  obtain ⟨y,hy,b⟩ := h.meets x
  exact fail (of_two_orbits s x (test n hn x nil _ h ⟨y,hy,b,bad_ne_norm s x b⟩))

end CatLib.Frobenius
