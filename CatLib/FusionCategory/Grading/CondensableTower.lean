/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:07:43 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CondensableIndex

/-! # Growth in a graded tower of connected étale algebras

Growing the degree support and growing the neutral part each cost
a factor of at least two. An embedding growing both has index at
least four. Counting these steps sharpens the bound on tower length.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G)
    {x y : CondensableAlgebraClass k C}

theorem two_le_degreeIndex (h : x ≤ y) (t : degreeSupport γ x < degreeSupport γ y) :
    2 ≤ degreeIndex γ x y := by
  have p := degreeIndex_pos γ h
  have q := (degreeIndex_eq_one_iff γ h).not.mpr t.ne
  omega

theorem two_le_neutralIndex (h : x ≤ y) (t : componentWeight γ 1 x < componentWeight γ 1 y) :
    2 ≤ neutralIndex γ x y := by
  apply (neutralIndex_gap γ h).resolve_left
  rw [neutralIndex,div_eq_one_iff_eq (zero_lt_one.trans_le (one_le_componentWeight_one γ x)).ne']
  exact t.ne'

theorem four_le_fpIndex (h : x ≤ y) (t : degreeSupport γ x < degreeSupport γ y)
    (u : componentWeight γ 1 x < componentWeight γ 1 y) : 4 ≤ x.fpIndex y := by
  rw [fpIndex_eq_degreeIndex_mul_neutralIndex γ h,show (4 : ℝ) = 2 * 2 by norm_num]
  have a : (2 : ℝ) ≤ degreeIndex γ x y := by exact_mod_cast two_le_degreeIndex γ h t
  exact mul_le_mul a (two_le_neutralIndex γ h u) (by norm_num) (Nat.cast_nonneg _)

variable (p : LTSeries (CondensableAlgebraClass k C))

/-- Steps growing the support and the neutral contribution at once. -/
def simultaneousSteps : Finset (Fin p.length) :=
  Finset.univ.filter fun i =>
    degreeSupport γ (p i.castSucc) < degreeSupport γ (p i.succ) ∧
      componentWeight γ 1 (p i.castSucc) < componentWeight γ 1 (p i.succ)

theorem pow_length_add_simultaneous_le_fpIndex :
    2 ^ (p.length + (simultaneousSteps γ p).card) ≤ p.head.fpIndex p.last := by
  let w (i : Fin p.length) : ℝ := 2 * (if i ∈ simultaneousSteps γ p then 2 else 1)
  have hw (i : Fin p.length) : w i ≤ (p i.castSucc).fpIndex (p i.succ) := by
    unfold w
    split
    next h =>
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp h).2
      rw [show (2 : ℝ) * 2 = 4 by norm_num]
      exact four_le_fpIndex γ (p.step i).le a b
    next => simpa using two_le_fpIndex (p.step i)
  have hn (i : Fin p.length) : 0 ≤ w i := by unfold w; split <;> norm_num
  have t := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => hn i) (fun i _ => hw i)
  unfold w at t
  rw [Finset.prod_mul_distrib,Finset.prod_const,← Finset.prod_filter,
    Finset.prod_const,prod_fpIndex] at t
  change 2 ^ (p.length + (simultaneousSteps γ p).card) ≤
    (p 0).fpIndex (p (Fin.last p.length))
  simpa [pow_add] using t

end CatLib.CondensableAlgebraClass
