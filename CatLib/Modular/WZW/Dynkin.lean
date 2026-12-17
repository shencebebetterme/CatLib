/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:24:18 +08:00
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The untwisted WZW alcove in Dynkin coordinates

We use the full weight lattice. In the basis of fundamental weights the
coordinates `a i` of a dominant weight are natural numbers. Its level is
`∑ i, m i * a i` where `m` lists the simple coroot coefficients of the
coroot of the highest long root. The affine coordinate is the remaining
level. We enumerate only the tuples within the level budget.

Node order follows Mathlib's `CartanMatrix` (indices start at zero).
In particular `G₂` has its long root first. See Bourbaki, *Lie Groups and
Lie Algebras*, Chapters 4–6, plates I–IX, and Kac, *Infinite-dimensional
Lie algebras*, §6.1, Table Aff 1.
-/

@[expose] public section
namespace CatLib.WZW

/-- Simple Dynkin types with rank bounds. Both presentations of `B₂ = C₂`
are available since their node order differs. -/
inductive DynkinType
  | A (n : ℕ) (h : 1 ≤ n := by decide)
  | B (n : ℕ) (h : 2 ≤ n := by decide)
  | C (n : ℕ) (h : 2 ≤ n := by decide)
  | D (n : ℕ) (h : 4 ≤ n := by decide)
  | E₆ | E₇ | E₈ | F₄ | G₂
  deriving DecidableEq

namespace DynkinType

/-- Number of finite simple roots. -/
abbrev rank : DynkinType → ℕ
  | .A n _ | .B n _ | .C n _ | .D n _ => n
  | .E₆ => 6
  | .E₇ => 7
  | .E₈ => 8
  | .F₄ => 4
  | .G₂ => 2

theorem rank_pos (t : DynkinType) : 0 < t.rank := by
  cases t <;> simp only [rank] <;> omega

/-- Ratio of the squared lengths of long to short roots. -/
def lacing : DynkinType → ℕ
  | .B .. | .C .. | .F₄ => 2
  | .G₂ => 3
  | _ => 1

theorem lacing_pos (t : DynkinType) : 0 < t.lacing := by cases t <;> simp [lacing]

/-- Comarks `mᵢ` in `θ∨ = ∑ i, mᵢ αᵢ∨` for the highest long root `θ`. -/
def comark : (t : DynkinType) → Fin t.rank → ℕ
  | .A .. | .C .. => fun _ => 1
  | .B n _ => fun i => if i.val = 0 ∨ i.val + 1 = n then 1 else 2
  | .D n _ => fun i => if i.val = 0 ∨ n ≤ i.val + 2 then 1 else 2
  | .E₆ => ![1, 2, 2, 3, 2, 1]
  | .E₇ => ![2, 2, 3, 4, 3, 2, 1]
  | .E₈ => ![2, 3, 4, 6, 5, 4, 3, 2]
  | .F₄ => ![2, 3, 2, 1]
  | .G₂ => ![2, 1]

theorem comark_pos (t : DynkinType) : ∀ i, 0 < t.comark i := by
  cases t with
  | A | C => intro i; exact Nat.one_pos
  | B | D => intro i; simp only [comark]; split <;> decide
  | _ => decide

/-- Minimal allowed level for the finite weight with Dynkin labels `a`. -/
def level (t : DynkinType) (a : Fin t.rank → ℕ) : ℕ :=
  ∑ i, t.comark i * a i

/-- The dual Coxeter number `h∨ = 1 + ⟨ρ, θ∨⟩`. -/
def dualCoxeter (t : DynkinType) : ℕ := (∑ i, t.comark i) + 1

theorem dualCoxeter_pos (t : DynkinType) : 0 < t.dualCoxeter :=
  Nat.succ_pos _

theorem one_lt_dualCoxeter (t : DynkinType) : 1 < t.dualCoxeter := by
  let i : Fin t.rank := ⟨0, t.rank_pos⟩
  exact Nat.succ_lt_succ ((t.comark_pos i).trans_le
    (Finset.single_le_sum (f := t.comark) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))

@[simp] theorem dualCoxeter_A (n : ℕ) (h : 1 ≤ n) :
    (A n h).dualCoxeter = n + 1 := by simp [dualCoxeter, comark, rank]

@[simp] theorem dualCoxeter_C (n : ℕ) (h : 2 ≤ n) :
    (C n h).dualCoxeter = n + 1 := by simp [dualCoxeter, comark, rank]

@[simp] theorem dualCoxeter_B (n : ℕ) (h : 2 ≤ n) :
    (B n h).dualCoxeter = 2 * n - 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have e (i : Fin n) : (B n h).comark i + (if i = a then 1 else 0) +
      (if i = b then 1 else 0) = 2 := by
    simp only [comark, Fin.ext_iff, a, b]
    split_ifs <;> omega
  have s := congrArg (fun f : Fin n → ℕ => ∑ i, f i) (funext e)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at s
  change (∑ i : Fin n, (B n h).comark i) + 1 = 2 * n - 1
  omega

@[simp] theorem dualCoxeter_D (n : ℕ) (h : 4 ≤ n) :
    (D n h).dualCoxeter = 2 * n - 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-2, by omega⟩
  let c : Fin n := ⟨n-1, by omega⟩
  have e (i : Fin n) : (D n h).comark i + (if i = a then 1 else 0) +
      (if i = b then 1 else 0) + (if i = c then 1 else 0) = 2 := by
    simp only [comark, Fin.ext_iff, a, b, c]
    split_ifs <;> omega
  have s := congrArg (fun f : Fin n → ℕ => ∑ i, f i) (funext e)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at s
  change (∑ i : Fin n, (D n h).comark i) + 1 = 2 * n - 2
  omega

@[simp] theorem dualCoxeter_E₆ : E₆.dualCoxeter = 12 := by decide
@[simp] theorem dualCoxeter_E₇ : E₇.dualCoxeter = 18 := by decide
@[simp] theorem dualCoxeter_E₈ : E₈.dualCoxeter = 30 := by decide
@[simp] theorem dualCoxeter_F₄ : F₄.dualCoxeter = 9 := by decide
@[simp] theorem dualCoxeter_G₂ : G₂.dualCoxeter = 4 := by decide

theorem coord_le_level (t : DynkinType) (a : Fin t.rank → ℕ) (i : Fin t.rank) :
    a i ≤ t.level a :=
  (Nat.le_mul_of_pos_left _ (t.comark_pos i)).trans
    (Finset.single_le_sum (f := fun j => t.comark j * a j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Translation by `ρ` adds one to each Dynkin coordinate and sends the
level bound to the strict affine inequality at shifted level `k + h∨`. -/
theorem level_le_iff_shifted (t : DynkinType) (k : ℕ) (a : Fin t.rank → ℕ) :
    t.level a ≤ k ↔ t.level (fun i => a i + 1) < k + t.dualCoxeter := by
  simp only [level, dualCoxeter, Nat.mul_add, Nat.mul_one, Finset.sum_add_distrib]
  omega

end DynkinType

/-- The level-`k` weights, in the basis of fundamental weights. -/
def Weight (t : DynkinType) (k : ℕ) := {a : Fin t.rank → ℕ // t.level a ≤ k}
  deriving DecidableEq

namespace Weight

/-- The tensor unit has all finite Dynkin labels zero. -/
def vacuum (t : DynkinType) (k : ℕ) : Weight t k :=
  ⟨fun _ => 0, by simp [DynkinType.level]⟩

instance (t : DynkinType) (k : ℕ) : Inhabited (Weight t k) := ⟨vacuum t k⟩

instance (t : DynkinType) : Unique (Weight t 0) where
  default := vacuum t 0
  uniq a := Subtype.ext <| funext fun i =>
    Nat.eq_zero_of_le_zero ((t.coord_le_level a.val i).trans a.property)

/-- Prepending one Dynkin coordinate gives an embedding of the tail tuples. -/
def prepend {n : ℕ} (a : ℕ) : (Fin n → ℕ) ↪ (Fin (n + 1) → ℕ) :=
  ⟨Fin.cons (α := fun _ => ℕ) a, Fin.cons_right_injective (α := fun _ => ℕ) a⟩

/-- Enumerate the disjoint slices of the simplex by the first coordinate.
Each slice receives the remaining level budget. -/
def tuples : {n : ℕ} → (Fin n → ℕ) → ℕ → Finset (Fin n → ℕ)
  | 0, _, _ => {fun _ => 0}
  | _ + 1, m, k =>
    (Finset.range (k / m 0 + 1)).disjiUnion
      (fun a => (tuples (Fin.tail m) (k - m 0 * a)).map (prepend a)) (by
        intro a _ b _ hab
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨z, _, e⟩ := Finset.mem_map.mp hy
        exact hab ((Fin.cons_injective2 (α := fun _ => ℕ)) e.symm).1)

/-- The enumeration contains precisely all nonnegative solutions of
`∑ i, m i * a i ≤ k`, for any positive integral coefficients. -/
theorem mem_tuples {n : ℕ} (m : Fin n → ℕ) (pos : ∀ i, 0 < m i)
    (k : ℕ) (a : Fin n → ℕ) :
    a ∈ tuples m k ↔ ∑ i, m i * a i ≤ k := by
  induction n generalizing k with
  | zero => simp [tuples, Subsingleton.elim a (fun _ => 0)]
  | succ n ih =>
    rw [tuples, Finset.mem_disjiUnion, Fin.sum_univ_succ]
    simp only [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (pos 0),
      Finset.mem_map, ih (Fin.tail m) (fun i => pos i.succ)]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      simp only [prepend, Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ]
      rw [Nat.mul_comm] at hb
      change ∑ i, m i.succ * c i ≤ k - m 0 * b at hc
      omega
    · intro h
      refine ⟨a 0, ?_, Fin.tail a, ?_, Fin.cons_self_tail (q := a)⟩
      · rw [Nat.mul_comm]; omega
      · change ∑ i : Fin n, m i.succ * a i.succ ≤ k - m 0 * a 0
        omega

instance instFintype (t : DynkinType) (k : ℕ) : Fintype (Weight t k) :=
  Fintype.subtype (tuples t.comark k) (mem_tuples t.comark t.comark_pos k)

/-- For `A₁` the single Dynkin coordinate is twice the spin. -/
def equivA1 (k : ℕ) : Weight (.A 1) k ≃ Fin (k + 1) where
  toFun a := ⟨a.val 0, Nat.lt_succ_of_le
    (((DynkinType.A 1).coord_le_level a.val 0).trans a.property)⟩
  invFun i := ⟨fun _ => i.val, by
    change (∑ _ : Fin 1, 1 * i.val) ≤ k
    simpa using Nat.le_of_lt_succ i.isLt⟩
  left_inv a := Subtype.ext <| funext fun i => congrArg a.val (Subsingleton.elim _ i)
  right_inv _ := rfl

theorem card_A1 (k : ℕ) : Fintype.card (Weight (.A 1) k) = k + 1 :=
  (Fintype.card_congr (equivA1 k)).trans (Fintype.card_fin _)

end Weight
end CatLib.WZW
