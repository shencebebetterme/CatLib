/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:14:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveFrames

/-! # Transporting a pentagon inside a longer ordered word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
variable {n a b c d e i j : ℕ}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {f : FreePair} {T : Intervals G n} {g h : G}

def Intervals.offset (T : Intervals G n) (l : e ≤ n) : Intervals G (n-e) where
  t i j := T.t (e+i) (e+j)
  nested := by
    intro a b i j ai ij jb bn
    exact T.nested (by omega) (by omega) (by omega) (by omega)
  apart := by
    intro a b i j ab bi ij jn
    exact T.apart (by omega) (by omega) (by omega) (by omega)

omit [T2Space G] in
theorem Coherent.offset (s : Coherent T f) (l : e ≤ n) : Coherent (T.offset l) f := by
  refine ⟨s.pentagon,?_⟩
  intro a b c d k ab bc cd dk kn
  exact s.face (a := e+a) (b := e+b) (c := e+c) (d := e+d) (e := e+k)
    (by omega) (by omega) (by omega) (by omega) (by omega)

omit [T2Space G] in
theorem offset_split (l : e ≤ n) :
    split (T.offset l) f a i j = split T f (e+a) (e+i) (e+j) := by
  induction j with
  | zero => rw [split_short (by omega),split_short (by omega)]
  | succ j ih =>
    by_cases v : i < j
    · rw [split_more v,ih,show e+(j+1)=e+j+1 by omega,split_more (by omega)]
      rfl
    rw [split_short (by omega),split_short (by omega)]

variable {l : e ≤ n}

theorem Fixes.attach (w : Coherent T f) (u : Fixes (T.offset l) f i j g)
    (ij : i ≤ j) (jn : j ≤ n-e) :
    Fixes T f (e+i) (e+j) (g * split T f 0 e n) := by
  rw [Fixes,offset_split,Nat.add_zero] at u
  have b : Fixes T f (e+i) (e+j) (split T f e (e+i) (e+j) * split T f 0 e n) :=
    Fixes.lower w (by omega) (by omega) (by omega) le_rfl
  simpa only [← mul_assoc,inv_mul_cancel_right] using b.mul u

theorem Step.attach (w : Coherent T f) (t : Step (T.offset l) f a b c d g h) :
    Step T f (e+a) (e+b) (e+c) (e+d)
      (g * split T f 0 e n) (h * split T f 0 e n) := by
  obtain ⟨ab,bc,cd,dn,u,v,k⟩ := t
  refine ⟨by omega,by omega,by omega,by omega,u.attach w (by omega) (by omega),
    v.attach w (by omega) (by omega),?_⟩
  rw [k,mul_assoc]
  rfl

theorem Reach.attach (w : Coherent T f) (u : Reach (T.offset l) f g) :
    Reach T f (g * split T f 0 e n) := by
  induction u with
  | one =>
    rw [one_mul]
    rcases Nat.eq_zero_or_pos e with z|v
    · subst e; rw [w.same le_rfl]; exact .one
    exact Reach.interval w v l le_rfl
  | next _ t ih => exact ih.next (t.attach w)

/-- The turns in a five-cut test may begin after an arbitrary initial block. -/
theorem Coherent.inside (s : Coherent T f) (ea : e < a) (ab : a < b) (bc : b < c)
    (cd : c < d) (dn : d ≤ n) :
    ∃ u v w z t, Reach T f u ∧ Step T f e a b c u v ∧ Step T f e a c d v w ∧
      Step T f a b c d w z ∧ Step T f e b c d u t ∧ Step T f e a b d t z := by
  have en : e ≤ n := by omega
  obtain ⟨u,v,w,z,t,m⟩ := (s.offset en).walk
    (a := a-e) (b := b-e) (c := c-e) (d := d-e)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have b₀ : e ≤ b := by omega
  have c₀ : e ≤ c := by omega
  have d₀ : e ≤ d := by omega
  refine ⟨_,v * split T f 0 e n,w * split T f 0 e n,z * split T f 0 e n,
    t * split T f 0 e n,m.reach.attach s,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_zero,Nat.add_sub_of_le ea.le,Nat.add_sub_of_le b₀,
      Nat.add_sub_of_le c₀,Nat.add_sub_of_le d₀] using m.first.attach s
  · simpa only [Nat.add_zero,Nat.add_sub_of_le ea.le,Nat.add_sub_of_le b₀,
      Nat.add_sub_of_le c₀,Nat.add_sub_of_le d₀] using m.second.attach s
  · simpa only [Nat.add_zero,Nat.add_sub_of_le ea.le,Nat.add_sub_of_le b₀,
      Nat.add_sub_of_le c₀,Nat.add_sub_of_le d₀] using m.third.attach s
  · simpa only [Nat.add_zero,Nat.add_sub_of_le ea.le,Nat.add_sub_of_le b₀,
      Nat.add_sub_of_le c₀,Nat.add_sub_of_le d₀] using m.fourth.attach s
  · simpa only [Nat.add_zero,Nat.add_sub_of_le ea.le,Nat.add_sub_of_le b₀,
      Nat.add_sub_of_le c₀,Nat.add_sub_of_le d₀] using m.fifth.attach s

end Association

end CatLib.Frobenius.Growth
