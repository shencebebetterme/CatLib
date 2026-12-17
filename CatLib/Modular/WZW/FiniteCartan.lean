/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:32:15 +08:00
-/
module

public import CatLib.Modular.WZW.QuantumDatum
public import CatLib.LinearAlgebra.PositiveVector
public import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite Cartan matrices for the WZW families

Positive integral vectors certify finite type uniformly in the rank.
These certificates live in the root lattice and pair strictly positively
with all simple coroots. Thus the associated roots and coroots can use
Mathlib's realisation over any field of characteristic zero.
-/

@[expose] public section
namespace CatLib.WZW.DynkinType
open Matrix

private theorem finite_of_vector (t : DynkinType) (v : Fin t.rank → ℤ)
    (hv : ∀ i, 0 < v i) (hp : ∀ i, 0 < ∑ j, t.cartan j i * v j) :
    t.cartan.IsFiniteCartan := by
  let w (i : Fin t.rank) : ℤ := t.d i
  have hw (i) : 0 < w i := Int.natCast_pos.mpr (t.d_pos i)
  have he : (diagonal w * t.cartan.transpose).IsSymm := by
    ext i j
    simpa only [transpose_apply, diagonal_mul] using t.cartan_symmetrized j i
  apply Matrix.IsFiniteCartan.transpose_iff.mp
  refine ⟨t.cartan_diag, fun i j h => t.cartan_nonpos j i h.symm, ?_, w, hw, ?_⟩
  · intro i j
    have h := he.apply i j
    simp only [diagonal_mul, transpose_apply] at h
    simpa [(hw i).ne', (hw j).ne'] using (congrArg (· = 0) h.symm).to_iff
  · apply posDef_of_positive_vector he _ v hv
    · intro i
      simpa only [mulVec, dotProduct, diagonal_mul, transpose_apply, mul_assoc, Finset.mul_sum]
        using mul_pos (hw i) (hp i)
    · intro i j hij
      rw [diagonal_mul, transpose_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (hw i).le (t.cartan_nonpos j i hij.symm)

/-! ## Classical types

Use one-based indices for the polynomial formula of the coefficient of
each simple root. A missing neighbor contributes zero. -/

/-- One-based coordinate vector with value `x` in position `a`, zero
everywhere if the position is outside `1,…,n`. -/
def entry (a : ℕ) (x : ℤ) {n : ℕ} (j : Fin n) : ℤ :=
  if j.val + 1 = a then x else 0

theorem sum_entry {n : ℕ} (a : ℕ) (x : ℤ) :
    ∑ j : Fin n, entry a x j = if 0 < a ∧ a ≤ n then x else 0 := by
  split
  · rename_i h
    let i : Fin n := ⟨a-1, by omega⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact ite_eq_left (show i.val + 1 = a by dsimp [i]; omega)
    · intro j _ hj
      exact ite_eq_right (show j.val + 1 ≠ a by
        intro he
        apply hj
        apply Fin.ext
        dsimp [i]
        omega)
  · rename_i h
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (show j.val + 1 ≠ a by omega)

private theorem finite_A (n : ℕ) (h : 1 ≤ n) : (A n h).cartan.IsFiniteCartan := by
  let u (x : ℕ) : ℤ := x * ((n : ℤ) + 1 - x)
  apply finite_of_vector (A n h) (fun i => u (i.val + 1))
  · intro i; have hi : i.val < n := i.isLt
    unfold u; exact mul_pos (by omega) (by omega)
  intro i
  have hi : i.val < n := i.isLt
  have e (j : Fin n) : CartanMatrix.A n j i * u (j.val+1) =
      entry (i.val+1) (2 * u (i.val+1)) j - entry i.val (u i.val) j -
        entry (i.val+2) (u (i.val+2)) j := by
    simp only [CartanMatrix.A, of_apply, entry]
    grind
  change 0 < ∑ j : Fin n, CartanMatrix.A n j i * u (j.val + 1)
  simp only [e, Finset.sum_sub_distrib, sum_entry]
  split_ifs <;> try omega
  all_goals
    simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith

private theorem finite_B (n : ℕ) (h : 2 ≤ n) : (B n h).cartan.IsFiniteCartan := by
  let u (x : ℕ) : ℤ := x * (2 * (n : ℤ) - x)
  apply finite_of_vector (B n h) (fun i => u (i.val + 1))
  · intro i; have hi : i.val < n := i.isLt
    unfold u; exact mul_pos (by omega) (by omega)
  intro i
  have hi : i.val < n := i.isLt
  have e (j : Fin n) : CartanMatrix.B n j i * u (j.val+1) =
      entry (i.val+1) (2 * u (i.val+1)) j -
      entry i.val ((if i.val + 1 = n then 2 else 1) * u i.val) j -
      entry (i.val+2) (u (i.val+2)) j := by
    simp only [CartanMatrix.B, of_apply, entry]
    grind
  change 0 < ∑ j : Fin n, CartanMatrix.B n j i * u (j.val + 1)
  simp only [e, Finset.sum_sub_distrib, sum_entry]
  split_ifs <;> try omega
  all_goals
    simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith

private theorem finite_D (n : ℕ) (h : 4 ≤ n) : (D n h).cartan.IsFiniteCartan := by
  let u (x : ℕ) : ℤ := if x + 2 ≤ n then 2 * x * (2 * ((n : ℤ) - 1) - x) else
    ((n : ℤ) - 1) ^ 2
  apply finite_of_vector (D n h) (fun i => u (i.val + 1))
  · intro i
    unfold u
    split
    · exact mul_pos (by omega) (by omega)
    · exact sq_pos_of_ne_zero (by omega)
  intro i
  have hi : i.val < n := i.isLt
  have e (j : Fin n) : CartanMatrix.D n j i * u (j.val+1) =
      entry (i.val+1) (2 * u (i.val+1)) j -
      entry (if i.val+1 = n then n-2 else i.val)
        (u (if i.val+1 = n then n-2 else i.val)) j -
      entry (i.val+2) (if i.val+3 ≤ n then u (i.val+2) else 0) j -
      entry (i.val+3) (if i.val+3 = n then u (i.val+3) else 0) j := by
    generalize u = f
    simp only [CartanMatrix.D, of_apply, entry]
    grind (splits := 14)
  change 0 < ∑ j : Fin n, CartanMatrix.D n j i * u (j.val + 1)
  simp only [e, Finset.sum_sub_distrib, sum_entry]
  split_ifs <;> try omega
  all_goals
    simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (show 2 ≤ n by omega)]
    split_ifs <;> first | omega | nlinarith

/-- Every listed Cartan matrix is of finite type. In the exceptional cases
the displayed vectors are twice the Weyl vector in simple-root coordinates. -/
theorem finiteCartan (t : DynkinType) : t.cartan.IsFiniteCartan := by
  cases t with
  | A n h => exact finite_A n h
  | B n h => exact finite_B n h
  | C n h =>
    change (CartanMatrix.C n).IsFiniteCartan
    rw [← CartanMatrix.B_transpose]
    exact (finite_B n h).transpose
  | D n h => exact finite_D n h
  | E₆ => exact finite_of_vector E₆ ![16,22,30,42,30,16] (by decide) (by decide)
  | E₇ => exact finite_of_vector E₇ ![34,49,66,96,75,52,27] (by decide) (by decide)
  | E₈ => exact finite_of_vector E₈ ![92,136,182,270,220,168,114,58] (by decide) (by decide)
  | F₄ => exact finite_of_vector F₄ ![16,30,42,22] (by decide) (by decide)
  | G₂ => exact finite_of_vector G₂ ![6,10] (by decide) (by decide)

end CatLib.WZW.DynkinType
