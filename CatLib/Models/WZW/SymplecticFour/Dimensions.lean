module

public import CatLib.Models.WZW.SymplecticFour.Cyclotomic
public import CatLib.Models.WZW.SymplecticFour.Fusion

/-! # Exact quantum dimensions of the thirty-five simples of `W(sp₆,4)`

A positive eigenvector of the vector graph is unique up to scale.
We certify an explicit eigenvector by four integer equations per vertex
in the real cyclotomic basis `1, x, y, z`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour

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

/-- Normalizing the vacuum to one fixes every entry of a positive
eigenvector on the vector graph. -/
theorem dim_unique (f : Label → ℝ) (r : ℝ) (pf : ∀ i, 0 < f i)
    (ef : ∀ i, ∑ j ∈ neighbors i, f j = r * f i)
    (unit : f empty = 1) (a : Label) : dim a = f a := by
  have e := le_antisymm (eigenvalue_le f dim r _ pf dim_pos ef dim_vector)
    (eigenvalue_le dim f _ r dim_pos pf dim_vector ef)
  subst r
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun i => dim i / f i)
    Finset.univ_nonempty
  let P (i) := dim i * f u = dim u * f i
  have le (i) : dim i * f u ≤ dim u * f i :=
    (div_le_div_iff₀ (pf i) (pf u)).mp (hu i (Finset.mem_univ _))
  have step (i j) (h : Adj i j) (hi : P i) : P j := by
    by_contra hj
    have lt : (∑ b ∈ neighbors i, dim b * f u) < ∑ b ∈ neighbors i, dim u * f b :=
      Finset.sum_lt_sum (fun b _ => le b)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, lt_of_le_of_ne (le j) hj⟩
    rw [← Finset.sum_mul, ← Finset.mul_sum, dim_vector, ef] at lt
    unfold P at hi
    linarith [congrArg (dim vector * ·) hi]
  have vac : P empty := by
    by_contra h
    exact connected (fun i => ¬P i) h (fun i j hij nh hj => nh (step j i
      ((adj_symm i j).mp hij) hj)) u rfl
  have result := connected P vac step a
  unfold P at vac result
  rw [unit, dim_empty, one_mul, mul_one] at vac
  exact mul_right_cancel₀ (pf u).ne' (result.trans (by rw [vac, mul_comm]))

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

/-- Exact dimensions on all Dynkin labels. -/
theorem dim_eq (i : Label) :
    dim i = (coeff i).1 + (coeff i).2.1 * x + (coeff i).2.2.1 * y + (coeff i).2.2.2 * z :=
  dim_unique value _ value_pos value_vector (by
    simp [value, A, B, C, D, show coeff empty = (1, 0, 0, 0) by decide]) i

end CatLib.WZW.SymplecticFour
