/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:30:02 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionSupport

/-! # Recovering exact vector fusion rows from their dimension sums -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

def mass (s : Finset (L)) := ∑ a ∈ s, a.qdim

theorem dim_sum (a b : L) : ∑ c, (mult a b c : ℝ) * c.qdim = a.qdim * b.qdim := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mult_cast,verlinde_qdim]

def Hits (a b : L) (s : Finset (L)) := ∀ c ∈ s, mult a b c ≠ 0

namespace Hits
variable {a b : Weight t k} {s r : Finset (Weight t k)}

theorem union (h : Hits a b s) (g : Hits a b r) : Hits a b (s ∪ r) :=
  fun c p => (mem_union.mp p).elim (h c) (g c)

theorem bound (h : Hits a b s) (c : L) :
    (if c ∈ s then 1 else 0 : ℕ) ≤ mult a b c := by
  split
  · exact Nat.pos_of_ne_zero (h _ ‹_›)
  exact Nat.zero_le _

theorem total (s : Finset (L)) : ∑ c, ((if c ∈ s then 1 else 0 : ℕ) : ℝ) * c.qdim = mass s := by
  simp [mass,ite_mul]

theorem term (h : Hits a b s) (c : L) :
    ((if c ∈ s then 1 else 0 : ℕ) : ℝ) * c.qdim ≤ mult a b c * c.qdim :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.bound c)) c.qdim_pos.le

theorem le (h : Hits a b s) : mass s ≤ a.qdim * b.qdim := by
  rw [← total,← dim_sum]
  exact sum_le_sum fun c _ => h.term c

theorem exact_row (h : Hits a b s) (e : mass s = a.qdim * b.qdim) (c : L) :
    mult a b c = if c ∈ s then 1 else 0 := by
  rw [← total,← dim_sum] at e
  have p := (sum_eq_sum_iff_of_le (s := univ) (fun x _ => h.term x)).mp e c (mem_univ c)
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ c.qdim_pos.ne' p.symm)

theorem character (h : Hits a b s) (e : mass s = a.qdim * b.qdim) (x : L) :
    (χ) a x * (χ) b x = ∑ c ∈ s, (χ) c x := by
  have r := congrFun (t.verlinde_mul k a b) x
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul] at r
  simpa [← mult_cast,h.exact_row e,ite_mul] using r.symm

end Hits

/-- A concave sequence starting at 2,2 cannot drop if the last
difference is nonnegative, or if the last value returns to 2. -/
theorem chain_constant (d : ℕ → ℝ) (first : d 0 = 2) (next : d 1 = 2)
    (step : ∀ i, 1 ≤ i → i ≤ m → d (i-1) + d (i+1) ≤ 2*d i)
    (last : d (m+1) = d m ∨ d (m+1) = 2) :
    ∀ i, i ≤ m+1 → d i = 2 := by
  have dec (i : ℕ) (hi : i ≤ m) : d (i+1) ≤ d i := by
    induction i with
    | zero => exact le_of_eq (next.trans first.symm)
    | succ i ih =>
      have s := step (i+1) (by omega) hi
      rw [Nat.add_sub_cancel] at s
      linarith [ih (by omega)]
  have rev (j : ℕ) (hj : j ≤ m) : d j ≤ d (j+1) := by
    by_contra! bad
    have drop (i) (p : j ≤ i) (q : i ≤ m) : d (i+1) < d i := by
      induction i, p using Nat.le_induction with
      | base => exact bad
      | succ i _ ih =>
        have s := step (i+1) (by omega) q
        rw [Nat.add_sub_cancel] at s
        linarith [ih (by omega)]
    have bound (i) (p : i ≤ m) : d i ≤ 2 := by
      induction i with
      | zero => exact first.le
      | succ i ih => exact (dec i (by omega)).trans (ih (by omega))
    rcases last with e|e <;> linarith [drop m hj le_rfl,bound m le_rfl]
  intro i hi
  induction i with
  | zero => exact first
  | succ i ih => exact (le_antisymm (dec i (by omega)) (rev i (by omega))).trans (ih (by omega))

end CatLib.WZW.Metaplectic
