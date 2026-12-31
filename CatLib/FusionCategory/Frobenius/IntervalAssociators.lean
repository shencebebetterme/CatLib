/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:10:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CabledPentagon

/-! # Profinite associators on intervals read from the left -/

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

/-- A family of interval twists in left-to-right order. A cut at zero
is the left end and a cut at n is the right end. -/
structure Intervals (G : Type) [Group G] (n : ℕ) where
  t : ℕ → ℕ → G
  nested : ∀ {a b i j}, a ≤ i → i ≤ j → j ≤ b → b ≤ n → Commute (t a b) (t i j)
  apart : ∀ {a b i j}, a ≤ b → b ≤ i → i ≤ j → j ≤ n → Commute (t a b) (t i j)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] in
def fromRight {s : ℕ → G} (h : Artin s n) : Intervals G n where
  t i j := Double.arc s (n-j) (n-i)
  nested := by
    intro a b i j ai ij jb bn
    exact Disk.Intervals.nested h _ _ _ _ (by omega) (by omega) (by omega)
  apart := by
    intro a b i j ab bi ij jn
    exact (disjoint h _ _ _ _ (by omega) (by omega)).symm

variable (T : Intervals G n) (f : FreePair)

/-- Move from ((A B) C) to (A (B C)). The internal twists may
be left in the two arguments because the word kills central factors. -/
def rotation (a b c d : ℕ) : G := evaluate (T.t a c) (T.t b d) f

structure Coherent : Prop where
  pentagon : PentagonWord f
  face : ∀ {a b c d e}, a < b → b < c → c < d → d < e → e ≤ n →
    rotation T f a b c e * rotation T f a c d e =
    rotation T f b c d e * rotation T f a b d e * rotation T f a b c d

variable {T f}

theorem coherent {s : ℕ → G} (h : Artin s n) (w : PentagonWord f) :
    Coherent (fromRight h) f := by
  refine ⟨w,?_⟩
  intro a b c d e ab bc cd de en
  exact Double.five w h (a := n-e) (b := n-d) (c := n-c) (d := n-b) (e := n-a)
    (by omega) (by omega) (by omega) (by omega) (by omega)

theorem central (w : PentagonWord f) (h : Commute x y) : evaluate x y f = 1 := by
  simpa only [one_mul,w.left,w.right] using w.drop_first (x := 1) (Commute.one_right _) h

theorem Coherent.empty_left (h : Coherent T f) (ac : a ≤ c) (cd : c ≤ d) (dn : d ≤ n) :
    rotation T f a a c d = 1 :=
  central h.pentagon (T.nested le_rfl ac cd dn).symm

theorem Coherent.empty_middle (h : Coherent T f) (ab : a ≤ b) (bd : b ≤ d) (dn : d ≤ n) :
    rotation T f a b b d = 1 :=
  central h.pentagon (T.apart ab le_rfl bd dn)

theorem Coherent.empty_right (h : Coherent T f) (ab : a ≤ b) (bc : b ≤ c) (cn : c ≤ n) :
    rotation T f a b c c = 1 :=
  central h.pentagon (T.nested ab bc le_rfl cn)

theorem Coherent.five (h : Coherent T f) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (de : d ≤ e) (en : e ≤ n) :
    rotation T f a b c e * rotation T f a c d e =
    rotation T f b c d e * rotation T f a b d e * rotation T f a b c d := by
  rcases ab.eq_or_lt with rfl|ab
  · rw [h.empty_left bc (by omega) en,h.empty_left (by omega) de en,
      h.empty_left bc cd (by omega),one_mul,mul_one,mul_one]
  rcases bc.eq_or_lt with rfl|bc
  · rw [h.empty_middle ab.le (by omega) en,h.empty_left cd de en,
      h.empty_middle ab.le cd (by omega),one_mul,mul_one]
  rcases cd.eq_or_lt with rfl|cd
  · rw [h.empty_middle (by omega) de en,h.empty_middle bc.le de en,
      h.empty_right ab.le bc.le (by omega),mul_one,one_mul,mul_one]
  rcases de.eq_or_lt with rfl|de
  · rw [h.empty_right (by omega) cd.le en,h.empty_right bc.le cd.le en,
      h.empty_right ab.le (by omega) en,mul_one,one_mul,one_mul]
  exact h.face ab bc cd de en

end Association

end CatLib.Frobenius.Growth
