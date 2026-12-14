module

public import CatLib.Models.WZW.SymplecticFour.Graph
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Dimension bounds from the vector graph

Let `N` denote adjacency. The first integer column `u` certifies
`400 N u ≤ 1611 u` in every row, bounding the Perron eigenvalue.
The second column `l` satisfies the opposite strict inequality away
from the two corners. Hence a positive eigenvector `d` minimizes
`d / l` at a corner. All the comparisons use exact integer arithmetic.
-/

@[expose] public section
namespace CatLib.WZW.SymplecticFour

/-- The possible outputs when a vector box is added or removed. -/
def neighbors (a : Label) := Finset.univ.filter (Adj a)

private def bounds (a : Label) : ℕ × ℕ :=
  match code a with
  | 0 | 4 => (2000, 2000)
  | 1 | 3 => (12055, 6613)
  | 2 => (20109, 10992)
  | 10 | 103 => (14219, 7856)
  | 11 | 102 => (40494, 22138)
  | 12 | 101 => (34329, 18782)
  | 13 | 100 => (8055, 4669)
  | 20 | 202 => (34329, 18775)
  | 21 | 201 => (48548, 26541)
  | 22 | 200 => (16219, 8949)
  | 30 | 301 => (36329, 19857)
  | 31 | 300 => (20109, 11016)
  | 40 | 400 => (14219, 7778)
  | 110 | 112 => (37157, 20360)
  | 111 => (74314, 40620)
  | 120 | 211 => (60603, 33127)
  | 121 | 210 => (50548, 27646)
  | 130 | 310 => (37157, 20312)
  | 220 => (48548, 26535)
  | _ => (0, 0)

private def u (a : Label) := (bounds a).1
private def l (a : Label) := (bounds a).2

set_option maxHeartbeats 3000000 in
private theorem upper : ∀ a : Label, 0 < u a ∧ 400 * ∑ b ∈ neighbors a, u b ≤ 1611 * u a := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem lower : ∀ a : Label, 0 < l a ∧
    (a ≠ empty → a ≠ rectangle → 4000 < l a ∧ 1611 * l a < 400 * ∑ b ∈ neighbors a, l b) := by
  decide +kernel

variable {d : Label → ℝ} {r : ℝ} (pos : ∀ a, 0 < d a)
  (eig : ∀ a, ∑ b ∈ neighbors a, d b = r * d a)
include pos eig

/-- On a connected vector graph, the symmetry exchanging the two corners
preserves every positive eigenvector. Compare its value with the value
at the rotated complement, and propagate equality from a maximal ratio. -/
theorem eigenvector_flip
    (conn : ∀ P : Label → Prop, P empty → (∀ a b, Adj a b → P a → P b) → ∀ a, P a)
    (a : Label) : d (flip a) = d a := by
  have flipEigen (i) : ∑ b ∈ neighbors i, d (flip b) = r * d (flip i) := by
    rw [← eig]
    apply Finset.sum_bij (fun j _ => flip j)
    · intro j hj
      simpa [neighbors, adj_flip] using hj
    · exact fun _ _ _ _ e => (show Function.Involutive flip from flip_flip).injective e
    · intro j hj
      refine ⟨flip j, ?_, flip_flip j⟩
      simpa [neighbors, ← adj_flip i (flip j), flip_flip] using hj
    · exact fun _ _ => rfl
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun i => d (flip i) / d i)
    Finset.univ_nonempty
  let P (i) := d (flip i) * d x = d (flip x) * d i
  have le (i) : d (flip i) * d x ≤ d (flip x) * d i :=
    (div_le_div_iff₀ (pos i) (pos x)).mp (hx i (Finset.mem_univ _))
  have step (i j) (h : Adj i j) (hi : P i) : P j := by
    by_contra hj
    have lt : (∑ b ∈ neighbors i, d (flip b) * d x) <
        ∑ b ∈ neighbors i, d (flip x) * d b :=
      Finset.sum_lt_sum (fun b _ => le b)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, lt_of_le_of_ne (le j) hj⟩
    rw [← Finset.sum_mul, ← Finset.mul_sum, flipEigen, eig] at lt
    unfold P at hi
    linarith [congrArg (r * ·) hi]
  have unit : P empty := by
    by_contra h
    exact conn (fun i => ¬P i) h (fun i j hij nh hj => nh (step j i
      ((adj_symm i j).mp hij) hj)) x rfl
  have all := conn P unit step
  have eq := all (flip x)
  unfold P at eq
  rw [flip_flip] at eq
  have e : d (flip x) = d x := by nlinarith [pos x, pos (flip x)]
  exact mul_right_cancel₀ (pos x).ne' ((all a).trans (by rw [e, mul_comm]))

private theorem eigenvalue_bound : 400 * r ≤ 1611 := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun i => d i / u i)
    Finset.univ_nonempty
  have up (i) : (0 : ℝ) < u i := by exact_mod_cast (upper i).1
  have h : (∑ b ∈ neighbors a, d b) * (u a : ℝ) ≤ d a * ∑ b ∈ neighbors a, (u b : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => (div_le_div_iff₀ (up b) (up a)).mp
      (ha b (Finset.mem_univ _))
  rw [eig] at h
  have h' : 400 * (∑ b ∈ neighbors a, (u b : ℝ)) ≤ 1611 * u a := by
    exact_mod_cast (upper a).2
  apply le_of_mul_le_mul_right _ (mul_pos (pos a) (up a))
  linarith [mul_le_mul_of_nonneg_left h' (pos a).le]

/-- Any positive eigenvector normalized to one at the two corners has
all other entries strictly larger than two. -/
theorem two_lt_of_eigenvector (one : d empty = 1) (full : d rectangle = 1)
    (a : Label) (ha : a ≠ empty) (ha' : a ≠ rectangle) : 2 < d a := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => d i / l i)
    Finset.univ_nonempty
  have lp (i) : (0 : ℝ) < l i := by exact_mod_cast (lower i).1
  have corner : j = empty ∨ j = rectangle := by
    by_contra! h
    have h' : 1611 * (l j : ℝ) < 400 * ∑ b ∈ neighbors j, (l b : ℝ) := by
      exact_mod_cast ((lower j).2 h.1 h.2).2
    have s : d j * (∑ b ∈ neighbors j, (l b : ℝ)) ≤
        (∑ b ∈ neighbors j, d b) * (l j : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun b _ => (div_le_div_iff₀ (lp j) (lp b)).mp
        (hj b (Finset.mem_univ _))
    rw [eig] at s
    linarith [mul_lt_mul_of_pos_left h' (pos j),
      mul_le_mul_of_nonneg_right (eigenvalue_bound pos eig) (mul_pos (pos j) (lp j)).le]
  have cmp := (div_le_div_iff₀ (lp j) (lp a)).mp (hj a (Finset.mem_univ _))
  have big : (4000 : ℝ) < l a := by exact_mod_cast ((lower a).2 ha ha').1
  rcases corner with rfl | rfl
  · rw [one, show l empty = 2000 by decide] at cmp
    push_cast at cmp
    linarith
  · rw [full, show l rectangle = 2000 by decide] at cmp
    push_cast at cmp
    linarith

end CatLib.WZW.SymplecticFour
