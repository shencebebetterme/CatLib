/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:02:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MappingIntervals

/-! # Reachable frames and moves before an internal cut -/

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

variable {T : Intervals G n} {g h k : G}

/-- A marked change of frame at two overlapping intervals. -/
structure Step (T : Intervals G n) (f : FreePair) (a b c d : ℕ) (g h : G) : Prop where
  ab : a < b
  bc : b < c
  cd : c < d
  dn : d ≤ n
  start : Fixes T f a c g
  finish : Fixes T f b d h
  move : h = rotation T f a b c d * g

inductive Reach (T : Intervals G n) (f : FreePair) : G → Prop
  | one : Reach T f 1
  | next {a b c d : ℕ} {g h : G} : Reach T f g → Step T f a b c d g h → Reach T f h

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
def Before (T : Intervals G n) (i : ℕ) (g : G) : Prop :=
  ∀ {x : G}, (∀ j l : ℕ, j ≤ l → l ≤ i → Commute x (T.t j l)) → Commute x g

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
theorem Before.one : Before T i 1 := fun _ => Commute.one_right _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
theorem Before.mul (v : Before T i g) (w : Before T i h) :
    Before T i (g*h) := fun q => (v q).mul_right (w q)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
theorem Before.mono (v : Before T i g) (ij : i ≤ j) : Before T j g :=
  fun q => v (fun a b ab bi => q a b ab (bi.trans ij))

theorem before (ab : a ≤ b) : Before T c (split T f a b c) :=
  fun h => split_commute ab (fun i j _ ij jc => h i j ij jc)

omit [T2Space G] in
theorem fixes_zero (w : Coherent T f) (cn : c ≤ n) (h : Commute (T.t 0 c) g) :
    Fixes T f 0 c g := by
  rwa [Fixes,w.same cn,inv_one,mul_one]

theorem Before.step (v : Before T i g) (w : Coherent T f)
    (hi : 0 < i) (ij : i < j) (jn : j < n) :
    Step T f 0 i j (j+1) (split T f 0 i j * g) (split T f 0 i (j+1) * g) := by
  have hj : j+1 ≤ n := jn
  refine ⟨hi,ij,by omega,hj,fixes_zero w (by omega) ?_,?_,?_⟩
  · exact (split_out le_rfl hi.le le_rfl (by omega)).mul_right
      (v fun _ _ _ h => T.nested (Nat.zero_le _) (by assumption) (by omega) (by omega))
  · have h : Commute (split T f 0 i (j+1)) g :=
      v fun _ _ u l => (split_left (Nat.zero_le _) u l hj).symm
    rw [h.eq]
    exact Fixes.start.mul (v fun _ _ u l => (T.apart u l (by omega) hj).symm)
  rw [split_more ij,mul_assoc]

theorem Reach.append (t : Reach T f g) (v : Before T i g) (w : Coherent T f)
    (hi : 0 < i) (ij : i ≤ j) (jn : j ≤ n) : Reach T f (split T f 0 i j * g) := by
  induction j,ij using Nat.le_induction with
  | base => rwa [split_short (by omega),one_mul]
  | succ j ij ih =>
    rcases ij.eq_or_lt with rfl|ij
    · rwa [split_short le_rfl,one_mul]
    exact (ih (by omega)).next (v.step w hi ij jn)

theorem Reach.interval (w : Coherent T f) (hi : 0 < i) (ij : i ≤ j) (jn : j ≤ n) :
    Reach T f (split T f 0 i j) := by
  simpa only [mul_one] using Reach.one.append Before.one w hi ij jn

end Association

end CatLib.Frobenius.Growth
