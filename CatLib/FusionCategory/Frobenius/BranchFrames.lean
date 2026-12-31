/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:22:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BranchRegrouping

/-! # A common frame for both branches at a cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

variable {n a b c d e i j : ℕ}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {T : Intervals G n} {f : FreePair} {K : Subgroup G}

def Kept (a b i j : ℕ) : Prop :=
  (a ≤ i ∧ j ≤ b) ∨ ((i ≤ a ∨ b ≤ i) ∧ (j ≤ a ∨ b ≤ j))

/-- Cross the gap from a to b in a single rotation. The remaining
moves avoid every intermediate cut strictly between a and b. -/
theorem Coherent.surround (w : Coherent T f) (ia : i ≤ a) (ab : a < b)
    (bj : b ≤ j) (jn : j ≤ n) (cl : IsClosed (K : Set G))
    (out : ∀ x y, x < y → y ≤ j → (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → T.t x y ∈ K) :
    ∃ h ∈ K, Fixes T f i j (h * split T f 0 a b) := by
  obtain ⟨g,m,c,e⟩ := w.suffix ia ab.le bj jn cl out
  rcases Nat.eq_zero_or_pos a with rfl|u
  · rw [w.same (by omega)]
    obtain rfl : i = 0 := by omega
    exact ⟨1,K.one_mem,by rw [one_mul,← w.same jn]; exact .start⟩
  have s := w.regroup (Nat.zero_le i) ia ab.le (bj.trans jn)
  have r : rotation T f 0 i a b ∈ K :=
    evaluate_mem cl (out _ _ u (by omega) (by omega) (by omega))
      (out _ _ (by omega) bj (by omega) (by omega)) f
  have p : split T f 0 i a ∈ K :=
    split_mem cl (by omega) fun x y _ xy ya => out x y xy (by omega) (by omega) (by omega)
  refine ⟨g * (rotation T f 0 i a b * split T f 0 i a),K.mul_mem m (K.mul_mem r p),?_⟩
  have eq : g * (rotation T f 0 i a b * split T f 0 i a) * split T f 0 a b =
      split T f i a b * split T f 0 i j := by
    rw [mul_assoc,mul_assoc,(split_sibling le_rfl (bj.trans jn)).eq,← mul_assoc (rotation ..),
      ← s,← mul_assoc,c.eq,mul_assoc,← e]
  rw [eq]
  exact Fixes.start.mul (split_out le_rfl ia bj jn)

/-- With the block (a,b] inserted, every interval on either branch
can be reached by multiplying the frame on the left within K. -/
theorem Coherent.cut_frame (w : Coherent T f) (ab : a < b) (bd : b ≤ d) (dn : d ≤ n)
    (ij : i < j) (jd : j ≤ d) (h : Kept a b i j)
    (cl : IsClosed (K : Set G)) (mem : ∀ x y, x < y → y ≤ d → Kept a b x y → T.t x y ∈ K) :
    ∃ g ∈ K, Fixes T f i j (g * split T f 0 a b) := by
  rcases h with ⟨ai,jb⟩|⟨u,v⟩
  · exact ⟨_,split_mem cl ai (fun x y ax xy yj => mem x y xy (by omega)
      (.inl ⟨ax,by omega⟩)),Fixes.lower w ai ij.le jb (bd.trans dn)⟩
  by_cases ja : j ≤ a
  · refine ⟨split T f 0 i j,split_mem cl (by omega)
      (fun x y _ xy yj => mem x y xy (by omega) (.inr ⟨by omega,by omega⟩)),?_⟩
    rw [(split_sibling ja (bd.trans dn)).eq]
    exact Fixes.start.mul (split_left (by omega) ij.le ja (bd.trans dn))
  by_cases bi : b ≤ i
  · refine ⟨split T f 0 i j,?_,?_⟩
    · induction j with
      | zero => exact K.one_mem
      | succ j ih =>
        by_cases l : i < j
        · rw [split_more l]
          apply K.mul_mem (evaluate_mem cl
            (mem 0 j (by omega) (by omega) (.inr ⟨by omega,by omega⟩))
            (mem i _ (by omega) jd (.inr ⟨by omega,by omega⟩)) f)
          exact ih l (by omega) (by omega) (by omega)
        rw [split_short (by omega)]
        exact K.one_mem
    rw [← (split_sibling bi (jd.trans dn)).eq]
    exact Fixes.start.mul (split_right (by omega) bi ij.le (jd.trans dn))
  exact w.surround (by omega) ab (by omega) (jd.trans dn) cl
    fun x y xy yj e l => mem x y xy (yj.trans jd) (.inr ⟨e,l⟩)

end Association

end CatLib.Frobenius.Growth
