/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:39:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OmissionPair

/-! # Contributions from disjoint sets of omitted marks -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r

/-- After splitting a nonempty set of omitted marks into two nonempty
parts, each split costs another dimension. -/
def StrictSplits : Prop :=
  ∀ (R U : Set S), (∀ i, i ∈ R ∨ i ∈ U) → (∃ i, i ∉ R) → (∃ i, i ∉ U) →
    ∀ p q : S, Gap p q → p ∈ R ∩ U → q ∈ R ∩ U →
    finrank ℂ (directions B R) + finrank ℂ (directions B U) <
      finrank ℂ (directions B (R ∩ U))

def NeighborImages : Prop :=
  ∀ l i m j : S, Four l i m j →
    finrank ℂ (fixed B i i) < finrank ℂ (refined B i m j l)

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x)

include w
omit [FiniteDimensional ℂ B] in
theorem missed : invisible B ≠ ⊥ := by
  intro e
  have h := (invisible_iff B b).mpr w.localize
  rw [e,Submodule.mem_bot] at h
  exact w.fail h

theorem split_bound {R U : Set S} (cover : ∀ i, i ∈ R ∨ i ∈ U)
    {i j : S} (hi : i ∉ R) (hj : j ∉ U) {p q : S} (gap : Gap p q)
    (hp : p ∈ R ∩ U) (hq : q ∈ R ∩ U) :
    finrank ℂ (directions B R) + finrank ℂ (directions B U) + finrank ℂ (invisible B) ≤
      finrank ℂ (directions B (R ∩ U)) := by
  let := finite B w.ok w.size w.level w.irr
  obtain ⟨s⟩ := hasSection B
  have sub : s.solutions R ⊔ s.solutions U ≤ s.solutions (R ∩ U) :=
    sup_le (fun _ h a d ha hd => h a d ha.1 hd.1) (fun _ h a d ha hd => h a d ha.2 hd.2)
  have le := Submodule.finrank_mono sub
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (s.solutions R) (s.solutions U)
  rw [s.disjoint w.ok w.size w.level w.irr (missed w) cover gap hp hq,finrank_bot,
    add_zero,s.count w.ok w.size hi,s.count w.ok w.size hj] at eq
  rw [s.count w.ok w.size (i := i) (R := R ∩ U) (fun h => hi h.1)] at le
  omega

theorem strict_splits : StrictSplits B := by
  let := finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  rintro R U cover ⟨i,hi⟩ ⟨j,hj⟩ p q g hp hq
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (split_bound w cover hi hj g hp hq)

theorem neighbor_images (size : 6 ≤ S.card) : NeighborImages B := by
  let := finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro l i m j h
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (refined_bound w size h)

omit w in
theorem NeighborImages.pair (h : NeighborImages B) {l i m j : S} (g : Four l i m j) :
    finrank ℂ (fixed B i i) + finrank ℂ (fixed B m m) + 2 +
      finrank ℂ (jointFixed B l i m j) ≤ finrank ℂ (fixed B i m) := by
  have := h _ _ _ _ g
  have := h _ _ _ _ g.reverse
  have := refined_sum B l i m j
  omega

end CatLib.Frobenius.External.Chord.Defect
