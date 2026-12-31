/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:16:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalFrames

/-! # Mapping interval changes of coordinates through a quotient -/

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

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] [T2Space H] {S : Intervals H n} {p : G →ₜ* H}

def Maps (p : G →ₜ* H) (T : Intervals G n) (S : Intervals H n) : Prop :=
  ∀ i j, p (T.t i j) = S.t i j

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [T2Space H] in
def push (p : G →ₜ* H) (T : Intervals G n) : Intervals H n where
  t i j := p (T.t i j)
  nested ai ij jb bn := (T.nested ai ij jb bn).map p
  apart ab bi ij jn := (T.apart ab bi ij jn).map p

omit [T2Space G] in
theorem Maps.rot (h : Maps p T S) (f : FreePair) (a b c d : ℕ) :
    p (rotation T f a b c d) = rotation S f a b c d := by
  rw [rotation,evaluate_map,h a c,h b d]; rfl

omit [T2Space G] in
theorem Maps.regroup (h : Maps p T S) (f : FreePair) (a b c : ℕ) :
    p (split T f a b c) = split S f a b c := by
  induction c with
  | zero => rw [split,split,map_one]
  | succ c ih =>
    rw [split,split]
    split_ifs
    · rw [map_mul,h.rot,ih]
    rw [map_one]

omit [T2Space G] in
theorem Maps.forward (h : Maps p T S) (w : Coherent T f) : Coherent S f := by
  refine ⟨w.pentagon,?_⟩
  intro a b c d e ab bc cd de en
  simpa only [map_mul,h.rot] using congrArg p (w.face ab bc cd de en)

omit [T2Space G] in
theorem Maps.backward (h : Maps p T S) (i : Injective p) (w : Coherent S f) :
    Coherent T f := by
  refine ⟨w.pentagon,?_⟩
  intro a b c d e ab bc cd de en
  apply i
  simp only [map_mul,h.rot,w.face ab bc cd de en]

def Act (T : Intervals G n) (f : FreePair) (σ : G →ₜ* G) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n →
    split T f 0 i j * σ (T.t i j) = T.t i j * split T f 0 i j

omit [T2Space G] in
theorem Maps.action (h : Maps p T S) {σ : G →ₜ* G} {τ : H →ₜ* H}
    (a : Act T f σ) (e : ∀ x, p (σ x) = τ (p x)) : Act S f τ := by
  intro i j ij jn
  simpa only [map_mul,e,h i j,h.regroup] using congrArg p (a i j ij jn)

theorem Coherent.chain (w : Coherent T f) (_ij : i < j) (jn : j < n) :
    left T f 0 i j (j+1) = split T f 0 i j ∧
    right T f 0 i j (j+1) = split T f 0 i (j+1) := by
  rw [left,right,w.same jn,split_short le_rfl,split_short (a := i) le_rfl,
    one_mul,one_mul,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

end Association

end CatLib.Frobenius.Growth
