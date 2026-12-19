/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:19:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwoCharts

/-! # One large branch and a transverse four-mark subgroup -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open External Disk.Cuts Boundary Chord Chord.Defect groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n r : ℕ} {S : Finset ℕ}
local notation "W" => bothEnds (S := S) n r

/-- Interval twists on a prescribed subset of marks, in the original
order and inside the moving group. -/
def branch (n r : ℕ) (S E : Finset ℕ) : Subgroup (orderedMoving (n := n) r 1 S) :=
  Subgroup.closure {g | ∃ a c : S, a.val ∈ E ∧ c.val ∈ E ∧ bothEnds n r a c = g}

theorem branch_mem {E : Finset ℕ} {a c : S} (ha : a.val ∈ E) (hc : c.val ∈ E) :
    W a c ∈ branch n r S E :=
  Subgroup.subset_closure ⟨a,c,ha,hc,rfl⟩

theorem branch_face (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (E : Finset ℕ) (lt : E.card < S.card) :
    ∃ face : OrderedFace n S, branch n r S E ≤ face.cut r := by
  obtain ⟨face,h⟩ := exists_face (r := r) ok size E lt
  refine ⟨face,(Subgroup.closure_le _).mpr ?_⟩
  have mem {u v : S} (hu : u.val ∈ E) (hv : v.val ∈ E) (e : u < v) :
      W u v ∈ face.cut r := by
    rw [both_lt e,edge,dite_eq_left e]
    exact h _ hu hv
  rintro _ ⟨a,c,ha,hc,rfl⟩
  rcases lt_trichotomy a c with h|h|h
  · exact mem ha hc h
  · rw [h,both_self]; exact Subgroup.one_mem _
  rw [both_swap]
  exact mem hc ha h

def fourMarks (i m j l : S) : Finset ℕ := {i.val,m.val,j.val,l.val}

theorem four_small (i m j l : S) (size : 5 ≤ S.card) :
    (fourMarks i m j l).card < S.card := by
  have a := Finset.card_insert_le i.val ({m.val,j.val,l.val} : Finset ℕ)
  have b := Finset.card_insert_le m.val ({j.val,l.val} : Finset ℕ)
  have c := Finset.card_le_two (a := j.val) (b := l.val)
  unfold fourMarks
  omega

variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

/-- Two based maps realizing the prescribed images. Both may have
nontrivial kernels. -/
def BranchFour (i m j l : S) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (A : Bool → Type)
    (_ : ∀ k, TopologicalSpace (A k)) (_ : ∀ k, PathConnectedSpace (A k))
    (U : Transport Y (orderedMoving (n := n) r 1 S))
    (g : ∀ k, C(A k,Y)) (a : ∀ k, A k),
    g true (a true) = g false (a false) ∧
    ((U.pull (g false)).loops (a false)).range = branch n r S (S.erase i.val) ∧
    ((U.pull (g true)).loops (a true)).range = branch n r S (fourMarks i m j l) ∧
    Nonempty (Representatives U B g)

theorem BranchFour.charts (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    {i m j l : S} (h : BranchFour B i m j l) : TwoCharts B i j := by
  obtain ⟨Y,ty,A,ta,pa,U,g,a,e,large,four,s⟩ := h
  refine ⟨Y,ty,A,ta,pa,U,g,a,e,?_,?_,?_,s⟩
  · intro k
    cases k with
    | false => rw [large]; exact branch_face ok size _ (Finset.card_erase_lt_of_mem i.property)
    | true => rw [four]; exact branch_face ok size _ (four_small _ _ _ _ size)
  · intro u v ui vi
    rw [large]
    exact branch_mem (Finset.mem_erase.mpr ⟨fun h => ui (Subtype.ext h),u.property⟩)
      (Finset.mem_erase.mpr ⟨fun h => vi (Subtype.ext h),v.property⟩)
  rw [four]
  exact branch_mem (by simp [fourMarks]) (by simp [fourMarks])

end CatLib.Frobenius.PathGeometry
