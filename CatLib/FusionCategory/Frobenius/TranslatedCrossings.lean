/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:12:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalRegrouping

/-! # Translating a Frobenius formula from the left end to any subinterval -/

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

omit [T2Space G] in
theorem split_pair (T : Intervals G n) (f : FreePair) (a i : ℕ) :
    split T f a i (i+2) = rotation T f a i (i+1) (i+2) := by
  rw [split_more (by omega),split_short le_rfl,mul_one]

theorem split_common (ab : a ≤ b) (dn : d ≤ n) :
    Commute (split T f a b c) (split T f a c d) :=
  (split_commute ab fun _ _ ai ij jc => (split_left ai ij jc dn).symm).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
def Local (T : Intervals G n) (x : G) (i j : ℕ) : Prop :=
  ∀ {k l}, k ≤ l → l ≤ n → (l ≤ i ∨ (k ≤ i ∧ j ≤ l)) → Commute x (T.t k l)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
theorem local_turn (T : Intervals G n) (ij : i ≤ j) (jn : j ≤ n) :
    Local T (T.t i j) i j := by
  rintro k l kl ln (h|⟨u,v⟩)
  · exact (T.apart kl h ij jn).symm
  exact (T.nested u ij v ln).symm

theorem Local.after (h : Local T x i j) (ai : a ≤ i) (ij : i ≤ j) (jc : j ≤ c) (cn : c < n) :
    Commute x (rotation T f 0 a c (c+1)) :=
  evaluate_commute (h (Nat.zero_le _) (by omega) (Or.inr ⟨Nat.zero_le _,jc⟩))
    (h (by omega) cn (Or.inr ⟨ai,by omega⟩)) f

theorem Local.transport (h : Local T x i j) (w : Coherent T f)
    (ai : a ≤ i) (ij : i ≤ j) (jn : j ≤ n)
    (m : split T f 0 i j * y = x * split T f 0 i j) :
    split T f a i j * (split T f 0 a j * y) = x * (split T f a i j * split T f 0 a j) := by
  have c : Commute x (split T f 0 a i) :=
    split_commute (Nat.zero_le _) fun _ _ _ kl li => h kl (by omega) (.inl li)
  have t : Commute x (rotation T f 0 a i j) :=
    evaluate_commute (h (Nat.zero_le _) (ij.trans jn) (.inl le_rfl))
      (h (ai.trans ij) jn (.inr ⟨ai,le_rfl⟩)) f
  have p := split_common (T := T) (f := f) (b := a) (c := i) (Nat.zero_le _) jn
  rw [← mul_assoc,w.regroup (Nat.zero_le _) ai ij jn,mul_assoc _ (split T f 0 i j),p.symm.eq,
    ← mul_assoc _ (split T f 0 a i),mul_assoc _ (split T f 0 i j),m,
    ← mul_assoc,(t.mul_right c).symm.eq,mul_assoc]

theorem Local.shift (h : Local T x i j) (w : Coherent T f)
    (ai : a ≤ i) (ij : i ≤ j) (jc : j ≤ c) (cn : c ≤ n)
    (m : split T f 0 i j * y = x * split T f 0 i j) :
    split T f a i j * (split T f 0 a c * y) = x * (split T f a i j * split T f 0 a c) := by
  induction c, jc using Nat.le_induction with
  | base => exact h.transport w ai ij cn m
  | succ c jc ih =>
    have p : Commute (split T f a i j) (rotation T f 0 a c (c+1)) :=
      evaluate_commute (split_out (Nat.zero_le _) ai jc (by omega)).symm
        (split_out le_rfl ai (by omega) cn).symm f
    rw [w.more (Nat.zero_le _) (ai.trans (ij.trans jc)) cn,mul_assoc _ _ y,← mul_assoc,p.eq,mul_assoc,ih (by omega),
      ← mul_assoc,(h.after ai ij jc cn).symm.eq,mul_assoc,← mul_assoc (split T f a i j),p.eq,mul_assoc]

end Association

end CatLib.Frobenius.Growth
