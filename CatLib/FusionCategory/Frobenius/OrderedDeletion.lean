/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:00:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedIntervals
public import CatLib.FusionCategory.Frobenius.MaskTwists
public import CatLib.FusionCategory.Frobenius.IntervalInfinity

/-! # Forgetting any set of strands in the ordered sphere quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open ArtinBraid Disk Disk.Intervals Sphere BraidPadding Disk.Cuts
variable {n m a b i j k r : ℕ}

namespace Delete
variable (p : Mask n m)

theorem count_zero : p.count 0 = 0 := by simp [Mask.count]

theorem count_all : p.count n = m := by
  simpa [Mask.count] using p.total

theorem outer {x : GroupOn n} (h : OuterTwist x) : OuterTwist (p.cut x) := by
  induction h with
  | full n =>
    rw [← full_interval,p.cut_twist _ _ (by omega),zero_add,count_all,count_zero,
      Nat.sub_zero,full_interval]
    exact .full _
  | complement n =>
    rw [← full_interval,External.addStrand_interval _ _ (by omega),p.cut_twist _ _ (by omega),
      zero_add,Nat.add_comm 1 n,count_all]
    have b : p.count 1 = 0 ∨ p.count 1 = 1 := by
      have t := p.next 0
      rw [count_zero,zero_add] at t
      rw [t,zero_add]; exact p.small _
    rcases b with e|e
    · rw [e,Nat.sub_zero,full_interval]; exact .full _
    cases m with
    | zero => have := p.bound 1; omega
    | succ m =>
      rw [e]
      change OuterTwist (twist (strand (m+1)) (0+1) m)
      rw [← External.addStrand_interval 0 m (by omega),full_interval]
      exact .complement _
  | conjugate h x ih =>
    rw [p.cut_conj h.disk.pure]
    exact (ih _).conjugate _

def raw : Pure n →* GroupOn m where
  toFun g := p.cut g.val
  map_one' := by rw [Subgroup.coe_one,Mask.cut,map_one]; rfl
  map_mul' g h := by rw [Subgroup.coe_mul,p.cut_mul,p.act_pure h.property]

def pure : Pure n →* Pure m :=
  (raw p).codRestrict (Pure m) (fun x => by
    have a : (Pure m).comap (raw p) = ⊤ := by
      apply bands
      intro i j ij jn
      change p.cut (band n i j).val ∈ Pure m
      exact (p.cut_disk (band_disk ..)).pure
    exact (show x ∈ (Pure m).comap (raw p) by rw [a]; trivial))

def orderedMap (r : ℕ) : Ordered r n →* Ordered r m :=
  QuotientGroup.lift (relations r (Pure n)) ((projection r (Pure m)).comp (pure p)) (by
    apply lift_condition
    · intro x h
      rw [map_pow]
      exact projection_period _ _ _ (p.cut_disk h)
    intro x h
    exact (QuotientGroup.eq_one_iff _).mpr (kill_outer r _ _ (outer p h)))

theorem between_map (r : ℕ) (ab : a < b) (bn : b ≤ n) (h : p.count a < p.count b) :
    orderedMap p r (projection r _ (between n a b)) =
      projection r _ (between m (p.count a) (p.count b)) := by
  apply congrArg (projection r (Pure m))
  apply Subtype.ext
  change p.cut (between n a b).val = _
  rw [between_val ab bn,p.cut_twist _ _ (by omega),Nat.add_sub_of_le ab.le,
    between_val h (p.bound b)]

end Delete

end Association

end CatLib.Frobenius.Growth
