/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:19:42 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Fusion

/-! # Dimensions from the directed level-four A₃ graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

def boxes (a : Label) := a.val 0 + 2*a.val 1 + 3*a.val 2
def reverseBoxes (a : Label) := 3*a.val 0 + 2*a.val 1 + a.val 2

private theorem reach (P : Label → Prop) (unit : P empty) (rel : Label → Label → Prop)
    (step : ∀ i j, rel i j → P i → P j) (f : Label → ℕ)
    (lower : ∀ i, i ≠ empty → ∃ j, rel j i ∧ f j < f i) (a : Label) : P a := by
  induction a using (measure f).wf.induction with
  | h a ih =>
    by_cases t : a = empty
    · exact t.symm ▸ unit
    obtain ⟨b,hb,lt⟩ := lower a t
    exact step b a hb (ih b lt)

theorem connected (P : Label → Prop) (unit : P empty)
    (step : ∀ a b, Adj a b → P a → P b) (a : Label) : P a :=
  reach P unit Adj step boxes (by decide +kernel) a

theorem connected_rev (P : Label → Prop) (unit : P empty)
    (step : ∀ a b, Adj b a → P a → P b) (a : Label) : P a :=
  reach P unit (fun i j => Adj j i) step reverseBoxes (by decide +kernel) a

private theorem eigenvalue_le (f g : Label → ℝ) (r s : ℝ)
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (ef : ∀ i, ∑ j ∈ neighbors i, f j = r * f i)
    (eg : ∀ i, ∑ j ∈ neighbors i, g j = s * g i) : r ≤ s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun i => f i / g i)
    Finset.univ_nonempty
  have h : (∑ j ∈ neighbors a, f j) * g a ≤ f a * ∑ j ∈ neighbors a, g j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => (div_le_div_iff₀ (pg b) (pg a)).mp
      (ha b (Finset.mem_univ _))
  rw [ef, eg] at h
  apply le_of_mul_le_mul_right _ (mul_pos (pf a) (pg a))
  linarith

/-- A positive eigenvector is determined by its value at the vacuum. -/
theorem eigenvector_proportional {d : Label → ℝ} {r : ℝ} (pos : ∀ a, 0 < d a)
    (eig : ∀ a, ∑ b ∈ neighbors a, d b = r * d a)
    (f : Label → ℝ) (s : ℝ) (pf : ∀ i, 0 < f i)
    (ef : ∀ i, ∑ j ∈ neighbors i, f j = s * f i)
    (unit : f empty = 1) (a : Label) : d a = d empty * f a := by
  have e := le_antisymm (eigenvalue_le f d s r pf pos ef eig)
    (eigenvalue_le d f r s pos pf eig ef)
  subst s
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun i => d i / f i)
    Finset.univ_nonempty
  let P (i) := d i * f u = d u * f i
  have le (i) : d i * f u ≤ d u * f i :=
    (div_le_div_iff₀ (pf i) (pf u)).mp (hu i (Finset.mem_univ _))
  have step (i j) (h : Adj i j) (hi : P i) : P j := by
    by_contra hj
    have lt : (∑ b ∈ neighbors i, d b * f u) < ∑ b ∈ neighbors i, d u * f b :=
      Finset.sum_lt_sum (fun b _ => le b)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, lt_of_le_of_ne (le j) hj⟩
    rw [← Finset.sum_mul, ← Finset.mul_sum, eig, ef] at lt
    unfold P at hi
    linarith [congrArg (r * ·) hi]
  have vac : P empty := by
    by_contra h
    exact connected_rev (fun i => ¬P i) h (fun i j hij nh hj => nh (step j i hij hj)) u rfl
  have result := connected P vac step a
  unfold P at vac result
  rw [unit, mul_one] at vac
  apply mul_right_cancel₀ (pf u).ne'
  rw [result, ← vac]
  ring

abbrev Coeff := ℕ × ℕ × ℕ × ℕ
def coeff (a : Label) : Coeff := match code a with
  | 0 | 4 | 40 | 400 => (1,0,0,0)
  | 1 | 3 | 13 | 31 | 100 | 130 | 300 | 310 => (0,0,1,0)
  | 2 | 10 | 22 | 30 | 103 | 200 | 220 | 301 => (2,1,0,0)
  | 11 | 21 | 102 | 110 | 112 | 120 | 201 | 211 => (0,0,1,1)
  | 12 | 101 | 121 | 210 => (3,2,0,0)
  | 20 | 202 => (2,2,0,0)
  | 111 => (4,4,0,0)
  | _ => 0

def y := Real.sqrt 2
def v := Real.sqrt (4 + 2 * y)
theorem y_pos : 0 < y := by unfold y; positivity
theorem y_sq : y ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem v_pos : 0 < v := by unfold v y; positivity
theorem v_sq : v ^ 2 = 4 + 2*y := Real.sq_sqrt (by unfold y; positivity)

def val (a : Coeff) : ℝ :=
  a.1 + a.2.1*y + a.2.2.1*v + a.2.2.2*y*v

private def timesV (a : Coeff) : Coeff :=
  (4*a.2.2.1 + 4*a.2.2.2,2*a.2.2.1 + 4*a.2.2.2,a.1,a.2.1)

private theorem step_coeff : ∀ i, ∑ j ∈ neighbors i, coeff j = timesV (coeff i) := by
  decide +kernel

private theorem step_val (i : Label) :
    ∑ j ∈ neighbors i, val (coeff j) = v * val (coeff i) := by
  let f : Coeff →+ ℝ := {
    toFun := val
    map_zero' := by simp [val]
    map_add' := by intros; simp [val]; ring }
  change ∑ j ∈ neighbors i, f (coeff j) = _
  rw [← map_sum, step_coeff]
  change val (timesV _) = _
  unfold timesV val
  push_cast
  linear_combination -((coeff i).2.2.1 + (coeff i).2.2.2 * y : ℝ) * v_sq -
    (2 * (coeff i).2.2.2 : ℝ) * y_sq

theorem dim_eq (i : Label) : dim i = val (coeff i) := by
  have p (a) : 0 < val (coeff a) := by
    have := y_pos
    have := v_pos
    have ha := (show ∀ i, 0 < (coeff i).1 ∨ 0 < (coeff i).2.2.1 by decide +kernel) a
    unfold val
    rcases ha with h|h <;> positivity
  have t := eigenvector_proportional dim_pos dim_vector _ v p step_val
    (by rw [show coeff empty = (1,0,0,0) by decide]; simp [val]) i
  simpa [dim_empty] using t

end CatLib.WZW.SpecialLinearFour
