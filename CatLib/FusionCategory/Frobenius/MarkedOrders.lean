/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:09:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameExpansion
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Spaces of functions with marked pole bounds

The integers in the pole table run from −n to n for a cover of
degree at most n. Indexing by the order of the local parameter
allows the ramification index to vary between different covers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K E B W : Type} [Field K] [Field E] [Algebra K E] {p n : ℕ}
    {x : E} {b : B → K}

abbrev Interval (n : ℕ) := Set.Icc (-(n : ℤ)) n

abbrev Table (B : Type) (n : ℕ) := B → Interval n → Interval n

def maxTable (B : Type) (n : ℕ) : Table B n := fun _ _ => ⟨n,by simp⟩

def update (d : Table B n) (i : B) (j : Fin p) : Table B n :=
  fun k e => if k = i then
    ⟨allowance (d i e) e j, OrderAt.allowance_bounds (d i e).property e.property j⟩
  else ⟨n,by simp⟩

def shift (x : E) (c : K) := x - algebraMap K E c

/-- The index for the point at infinity can use the same translate as
a finite point. Its order has the opposite sign. -/
structure Marked (E W : Type) [Field E] [Algebra K E] (p n : ℕ) (x : E) (b : B → K) where
  o : W → OrderAt E
  tag : W → Option B
  nz : ∀ c : K, shift x c ≠ 0
  constant : ∀ w c, (o w).AtLeast 0 (algebraMap K E c)
  order : ∀ w i, tag w = some i →
    - (n : ℤ) ≤ (o w).v (shift x (b i)) ∧ (o w).v (shift x (b i)) ≤ n
  prime : ∀ w i, tag w = some i → ¬(p : ℤ) ∣ (o w).v (shift x (b i))
  good : ∀ w, tag w = none → ∃ c : K, (o w).v (shift x c) = 1
  regular : ∀ w i, tag w = none → (o w).AtLeast 0 (shift x (b i))
  lower : ∀ w i, (o w).AtLeast (-(n : ℤ)) (shift x (b i))

namespace Marked
variable (M : Marked E W p n x b)

def budget (d : Table B n) (w : W) : ℤ :=
  match t : M.tag w with
  | none => 0
  | some i => d i ⟨_,M.order w i t⟩

theorem ordinary (d : Table B n) {w : W} (z : M.tag w = none) : M.budget d w = 0 := by
  unfold budget
  split <;> simp_all

theorem at_tag (d : Table B n) {w : W} {i : B} (h : M.tag w = some i) :
    M.budget d w = d i ⟨_,M.order w i h⟩ := by
  unfold budget
  split
  · rename_i e
    exact (by rw [h] at e; contradiction)
  · rename_i k e
    obtain rfl := Option.some.inj (e.symm.trans h)
    rfl

theorem bounds (d : Table B n) (w : W) : -(n : ℤ) ≤ M.budget d w ∧ M.budget d w ≤ n := by
  cases h : M.tag w with
  | none => simp [M.ordinary d h]
  | some i => rw [M.at_tag d h]; exact (d i _).property

theorem raised (d : Table B n) (i : B) (j : Fin p) {w : W} (e : M.tag w = some i) :
    M.budget (update d i j) w = allowance (M.budget d w) ((M.o w).v (shift x (b i))) j := by
  rw [M.at_tag _ e,M.at_tag _ e]
  simp [update]

theorem elsewhere (d : Table B n) (i : B) (j : Fin p) {w : W} {k : B} (e : M.tag w = some k)
    (ne : k ≠ i) : M.budget (update d i j) w = n := by
  rw [M.at_tag _ e]
  simp [update,ne]

def sections (a : W → ℤ) : Submodule K E where
  carrier := {z | ∀ w, (M.o w).AtLeast (-a w) z}
  zero_mem' w := (M.o w).zero _
  add_mem' u v w := (u w).add (v w)
  smul_mem' c _ m w := by
    rw [Algebra.smul_def]
    exact ((M.constant w c).mul (m w)).mono (by simp)

abbrev space (d : Table B n) := M.sections (M.budget d)

theorem mem_space {d : Table B n} {f : E} :
    f ∈ M.space d ↔ ∀ w, (M.o w).AtLeast (-M.budget d w) f := Iff.rfl

variable [Fact p.Prime] [CharP K p] [CharP E p] [PerfectRing K p]

theorem recenter {c a : K} {w : W} {s t : ℤ} {f : Fin p → E}
    (ram : ¬(p : ℤ) ∣ (M.o w).v (shift x c))
    (m : (M.o w).AtLeast (-s) (expand (shift x a) f))
    (bd : ∀ j : Fin p, allowance s ((M.o w).v (shift x c)) j ≤ t) (j : Fin p) :
    (M.o w).AtLeast (-t) (f j) := by
  obtain ⟨z,r⟩ := (frobeniusEquiv K p).surjective (c-a)
  change z^p = c-a at r
  apply (M.o w).recenter _ (M.nz c) ram (M.constant w z) _ f m bd j
  rw [shift,shift,← map_pow,r,map_sub]
  abel

theorem components {d : Table B n} {f : Fin p → E} {i : B}
    (m : expand (shift x (b i)) f ∈ M.space d) (j : Fin p) :
    f j ∈ M.space (update d i j) := by
  rw [M.mem_space] at m ⊢
  intro w
  cases e : M.tag w with
  | none =>
    obtain ⟨c,hc⟩ := M.good w e
    rw [M.ordinary _ e]
    apply M.recenter (c := c) _ (m w) _ j
    · rw [hc,Int.natCast_dvd]
      simpa using (Fact.out : p.Prime).not_dvd_one
    intro k
    rw [M.ordinary _ e,hc,OrderAt.regular_allowance]
  | some k =>
    by_cases eq : k = i
    · subst k
      rw [M.raised d i j e]
      exact ((M.o w).expansion_iff Fact.out (M.nz _) (M.prime _ _ e) f).mp (m w) j
    rw [M.elsewhere _ _ _ e eq]
    exact M.recenter (M.prime _ _ e) (m w) (fun l =>
      (OrderAt.allowance_bounds (M.bounds d w) (M.order w _ e) l).2) j

omit [PerfectRing K p] [CharP K p] [CharP E p] in
theorem selected {d : Table B n} {i : B} {f : Fin p → E}
    (h : ∀ j, f j ∈ M.space (update d i j)) {w : W} (e : M.tag w = some i) :
    (M.o w).AtLeast (-M.budget d w) (expand (shift x (b i)) f) := by
  apply ((M.o w).expansion_iff Fact.out (M.nz _) (M.prime _ _ e) f).mpr
  intro j
  rw [← M.raised _ _ _ e]
  exact M.mem_space.mp (h j) w

section Height
omit [Fact p.Prime] [CharP K p] [CharP E p] [PerfectRing K p]

def budgetAt (h : ℕ) (w : W) : ℤ := if M.tag w = none then 0 else h

abbrev level (h : ℕ) := M.sections (M.budgetAt h)

theorem mem_level {h : ℕ} {f : E} :
    f ∈ M.level h ↔ ∀ w, (M.o w).AtLeast (-M.budgetAt h w) f := Iff.rfl

theorem mono {h j : ℕ} (le : h ≤ j) : M.level h ≤ M.level j := by
  intro f m
  exact M.mem_level.mpr fun w => (M.mem_level.mp m w).mono (by
    unfold budgetAt
    split <;> omega)

theorem max_eq : M.space (maxTable B n) = M.level n := by
  have e : M.budget (maxTable B n) = M.budgetAt n := by
    ext w
    cases k : M.tag w with
    | none => rw [M.ordinary _ k,budgetAt,ite_eq_left k]
    | some i =>
      rw [M.at_tag _ k]
      simp [budgetAt,k,maxTable]
  unfold space
  rw [e]

theorem le_level (d : Table B n) : M.space d ≤ M.level n := by
  intro f m
  exact M.mem_level.mpr fun w => (M.mem_space.mp m w).mono <| neg_le_neg <| by
    rw [budgetAt]
    split
    · rename_i h
      exact le_of_eq (M.ordinary _ h)
    exact (M.bounds d w).2

/-- A coarse pole bound sufficient for checking equality by evaluation. -/
theorem expanded {f : Fin p → E} (i : B) (m : ∀ j, f j ∈ M.level n) :
    expand (shift x (b i)) f ∈ M.level ((p+p)*n) := by
  apply M.mem_level.mpr
  intro w
  apply OrderAt.sum
  intro j _
  have z := M.mem_level.mp (m j) w
  by_cases h : M.tag w = none
  · rw [budgetAt,ite_eq_left h] at z ⊢
    exact (((M.regular w i h).pow j.val).mul (z.pow p)).mono (by simp)
  rw [budgetAt,ite_eq_right h] at z ⊢
  apply (((M.lower w i).pow j.val).mul (z.pow p)).mono
  simp only [Nat.cast_mul,Nat.cast_add,mul_neg,add_mul]
  have lt : (j.val : ℤ) ≤ p := by exact_mod_cast j.isLt.le
  have := mul_le_mul_of_nonneg_right lt (show (0 : ℤ) ≤ n by omega)
  omega

theorem enough [Fact p.Prime] : n ≤ (p+p)*n := by
  have h := (Fact.out : p.Prime).pos
  exact Nat.le_mul_of_pos_left _ (by omega)

end Height

/-- Pole reduction for separating two points without choosing a genus bound. -/
theorem reduce_level {f : Fin p → E} (i : B) (h : ℕ) (le : n ≤ h)
    (m : expand (shift x (b i)) f ∈ M.level (h+1)) (j : Fin p) : f j ∈ M.level h := by
  apply M.mem_level.mpr
  intro w
  have mw := M.mem_level.mp m w
  cases e : M.tag w with
  | none =>
    obtain ⟨c,hc⟩ := M.good w e
    rw [budgetAt,ite_eq_left e] at mw ⊢
    apply M.recenter (c := c) _ mw _ j
    · rw [hc,Int.natCast_dvd]
      simpa using (Fact.out : p.Prime).not_dvd_one
    intro k
    rw [hc,OrderAt.regular_allowance]
  | some k =>
    simp only [budgetAt,e,reduceCtorEq,↓reduceIte] at mw ⊢
    apply M.recenter (M.prime _ _ e) mw _ j
    intro l
    have a := (M.order w k e).2
    have s := (Fact.out : p.Prime).two_le
    have t := l.isLt
    have v := mul_le_mul_of_nonneg_left (show (M.o w).v (shift x (b k)) ≤ h from by omega)
      (show (0 : ℤ) ≤ l.val by omega)
    have q := mul_le_mul_of_nonneg_right (show (l.val : ℤ)+1 ≤ p from by omega)
      (show (0 : ℤ) ≤ h by omega)
    rw [add_mul,one_mul,mul_comm (p : ℤ)] at q
    rw [allowance,Int.ediv_le_iff_le_mul (show 0 < (p : ℤ) by omega)]
    omega

end Marked

end CatLib.Frobenius.External.Companion.Evaluation
