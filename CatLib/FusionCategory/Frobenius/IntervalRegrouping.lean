/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:11:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalAssociators

/-! # Regrouping a left-associated word at an arbitrary cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set Disk.Intervals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
variable {n a b c d e i j : ℕ}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {f : FreePair} {x y : G}

variable {T : Intervals G n}

/-- Insert the two parentheses around the block to the right of b. -/
def split (T : Intervals G n) (f : FreePair) (a b : ℕ) : ℕ → G
  | 0 => 1
  | d+1 => if b < d then rotation T f a b d (d+1) * split T f a b d else 1

omit [T2Space G] in
theorem split_short (h : c ≤ b+1) : split T f a b c = 1 := by
  cases c with
  | zero => rfl
  | succ c => rw [split,ite_eq_right (show ¬b < c by omega)]

omit [T2Space G] in
theorem split_more (h : b < c) :
    split T f a b (c+1) = rotation T f a b c (c+1) * split T f a b c := by
  rw [split,ite_eq_left h]

theorem Coherent.more (w : Coherent T f) (ab : a ≤ b) (bc : b ≤ c) (cn : c < n) :
    split T f a b (c+1) = rotation T f a b c (c+1) * split T f a b c := by
  rcases bc.eq_or_lt with rfl|h
  · rw [w.empty_middle ab (by omega) cn,split_short le_rfl,split_short (by omega),one_mul]
  exact split_more h

theorem Coherent.same (w : Coherent T f) (cn : c ≤ n) :
    split T f a a c = 1 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    by_cases h : a < c
    · rw [split_more h,w.empty_left h.le (by omega) cn,one_mul,ih (by omega)]
    exact split_short (by omega)

theorem split_commute (ab : a ≤ b)
    (q : ∀ i j, a ≤ i → i ≤ j → j ≤ c → Commute x (T.t i j)) :
    Commute x (split T f a b c) := by
  induction c with
  | zero => exact Commute.one_right _
  | succ c ih =>
    by_cases h : b < c
    · rw [split_more h]
      exact (evaluate_commute (q a c le_rfl (by omega) (by omega))
        (q b (c+1) ab (by omega) le_rfl) f).mul_right
        (ih fun i j u v k => q i j u v (by omega))
    rw [split_short (by omega)]
    exact Commute.one_right _

theorem split_left (ai : a ≤ i) (ij : i ≤ j) (jb : j ≤ b) (cn : c ≤ n) :
    Commute (T.t i j) (split T f a b c) := by
  induction c with
  | zero => exact Commute.one_right _
  | succ c ih =>
    by_cases h : b < c
    · rw [split_more h]
      exact (evaluate_commute (T.nested ai ij (by omega) (by omega)).symm
        (T.apart ij jb (by omega) cn) f).mul_right (ih (by omega))
    rw [split_short (by omega)]
    exact Commute.one_right _

theorem split_out (ia : i ≤ a) (ab : a ≤ b) (cj : c ≤ j) (jn : j ≤ n) :
    Commute (T.t i j) (split T f a b c) :=
  split_commute ab fun _ _ u v l => T.nested (ia.trans u) v (l.trans cj) jn

theorem split_right (ab : a ≤ b) (ci : c ≤ i) (ij : i ≤ j) (jn : j ≤ n) :
    Commute (T.t i j) (split T f a b c) :=
  split_commute ab fun _ _ _ v l => (T.apart v (l.trans ci) ij jn).symm

/-- Both routes from the left comb to three consecutive blocks agree.
The move across the final edge is a single word at the two overlapping twists. -/
theorem Coherent.regroup (w : Coherent T f) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (dn : d ≤ n) :
    split T f b c d * split T f a b d =
      rotation T f a b c d * split T f a c d * split T f a b c := by
  induction d, cd using Nat.le_induction with
  | base => rw [w.empty_right ab bc dn,split_short (b := c) (by omega),split_short (b := c) (by omega),one_mul,one_mul,one_mul]
  | succ d cd ih =>
    have t : Commute (split T f b c d) (rotation T f a b d (d+1)) :=
      evaluate_commute (split_out ab bc le_rfl (by omega)).symm
        (split_out le_rfl bc (by omega) dn).symm f
    rw [w.more bc cd dn,w.more ab (by omega) dn,w.more (ab.trans bc) cd dn,
      mul_assoc,← mul_assoc (split T f b c d),t.eq,mul_assoc _ (split T f b c d),ih (by omega)]
    simp only [← mul_assoc]
    rw [w.five ab bc cd (by omega) dn]

end Association

end CatLib.Frobenius.Growth
