/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:11:42 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Cyclotomic
public import CatLib.Models.WZW.SymplecticFour.Steps
public import CatLib.Modular.WZW.TypeCVectorClosure

/-! # The positive eigenvector of the vector graph

Two positive eigenvectors are proportional. The ratios reach a maximum
on the finite graph and equality propagates to the neighbors of every
maximizer. We certify a positive eigenvector in the real cyclotomic
basis `1, x, y, z` by four integer equations at each vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour

/-- The possible outputs when a vector box is added or removed. -/
def neighbors (a : Label) := Finset.univ.filter (Adj a)

/-- The positive vector steps alone reach every diagram. -/
theorem connected (P : Label → Prop) (unit : P empty)
    (step : ∀ a b, Adj a b → P a → P b) (a : Label) : P a :=
  TypeC.vector_induction (n := 3) (k := 4) (by decide) (P := P) unit
    (fun i j l he => step i j ((step_iff i j).mp ⟨(true,l), he⟩)) a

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
    exact connected (fun i => ¬P i) h (fun i j hij nh hj => nh (step j i
      ((adj_symm i j).mp hij) hj)) u rfl
  have result := connected P vac step a
  unfold P at vac result
  rw [unit, mul_one] at vac
  apply mul_right_cancel₀ (pf u).ne'
  rw [result, ← vac]
  ring

/-- The four coordinates of the FP dimension in the cosine basis. -/
def coeff (a : Label) : ℕ × ℕ × ℕ × ℕ :=
  match code a with
  | 0 | 4 => (1, 0, 0, 0)
  | 1 | 3 => (2, 1, 1, 1)
  | 2 | 31 | 300 => (2, 2, 2, 2)
  | 10 | 40 | 103 | 400 => (2, 2, 1, 0)
  | 11 | 102 => (6, 5, 3, 1)
  | 12 | 20 | 101 | 202 => (4, 4, 3, 2)
  | 13 | 100 => (0, 1, 1, 1)
  | 21 | 201 | 220 => (6, 6, 4, 2)
  | 22 | 200 => (3, 2, 1, 0)
  | 30 | 301 => (5, 4, 3, 2)
  | 110 | 112 | 130 | 310 => (4, 4, 4, 2)
  | 111 => (8, 8, 8, 4)
  | 120 | 211 => (8, 7, 5, 3)
  | 121 | 210 => (7, 6, 4, 2)
  | _ => (0, 0, 0, 0)

private def A (i : Label) := (coeff i).1
private def B (i : Label) := (coeff i).2.1
private def C (i : Label) := (coeff i).2.2.1
private def D (i : Label) := (coeff i).2.2.2

set_option maxHeartbeats 7000000 in
private theorem check : ∀ i : Label, 0 < A i + B i ∧
    ∑ j ∈ neighbors i, A j = 2 * (B i + C i + D i) ∧
    ∑ j ∈ neighbors i, B j = A i + B i + 2 * C i + D i ∧
    ∑ j ∈ neighbors i, C j = A i + 2 * B i ∧
    (∑ j ∈ neighbors i, D j) + D i = A i + B i := by
  decide +kernel

private def value (i : Label) : ℝ :=
  A i + B i * x + C i * y + D i * z

private theorem value_pos (i : Label) : 0 < value i := by
  have hx := x_pos
  have hy := y_pos
  have hz := z_pos
  have h := (check i).1
  unfold value
  rcases (show 0 < A i ∨ 0 < B i by omega) with ha | hb <;> positivity

set_option maxHeartbeats 800000 in
private theorem value_vector (i : Label) :
    ∑ j ∈ neighbors i, value j = (x + y + z) * value i := by
  obtain ⟨_, a, b, c, d⟩ := check i
  have h : (∑ j ∈ neighbors i, (D j : ℝ)) + D i = A i + (B i : ℝ) := by exact_mod_cast d
  unfold value
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [a, b, c]
  push_cast
  linear_combination z * h - (B i : ℝ) * x_sq - (C i : ℝ) * y_sq - (D i : ℝ) * z_sq -
    (B i + (C i : ℝ)) * xy - (B i + (D i : ℝ)) * xz - (C i + (D i : ℝ)) * yz

variable {d : Label → ℝ} {r : ℝ} (pos : ∀ a, 0 < d a)
  (eig : ∀ a, ∑ b ∈ neighbors a, d b = r * d a)
include pos eig

/-- Recover the cyclotomic eigenvector after normalizing the vacuum. -/
theorem eigenvector_coeff
    (i : Label) :
    d i = d empty * ((coeff i).1 + (coeff i).2.1 * x + (coeff i).2.2.1 * y + (coeff i).2.2.2 * z) :=
  eigenvector_proportional pos eig value _ value_pos value_vector (by
    simp [value, A, B, C, D, show coeff empty = (1, 0, 0, 0) by decide]) i

/-- Rotation of the complement preserves all four coefficients. -/
theorem eigenvector_flip
    (a : Label) : d (flip a) = d a := by
  have h : ∀ i : Label, coeff (flip i) = coeff i := by decide +kernel
  rw [eigenvector_coeff pos eig (flip a), h, ← eigenvector_coeff pos eig a]

/-- Off the two corners, the coefficients of `x` and `y` are both
positive, so every such entry strictly exceeds two. -/
theorem two_lt_of_eigenvector (one : d empty = 1)
    (a : Label) (ha : a ≠ empty) (ha' : a ≠ rectangle) : 2 < d a := by
  have h : ∀ i : Label, i ≠ empty → i ≠ rectangle → 1 ≤ B i ∧ 1 ≤ C i := by decide +kernel
  have b : (1 : ℝ) ≤ B a := by exact_mod_cast (h a ha ha').1
  have c : (1 : ℝ) ≤ C a := by exact_mod_cast (h a ha ha').2
  have hx : 1 < x := by nlinarith [x_sq, x_pos, y_pos]
  have hy : 1 < y := by nlinarith [y_sq, y_pos]
  rw [eigenvector_coeff pos eig a, one, one_mul]
  change 2 < (A a : ℝ) + B a * x + C a * y + D a * z
  linarith [le_mul_of_one_le_left x_pos.le b, le_mul_of_one_le_left y_pos.le c,
    Nat.cast_nonneg (α := ℝ) (A a), mul_nonneg (Nat.cast_nonneg (D a)) z_pos.le]

end CatLib.WZW.SymplecticFour
