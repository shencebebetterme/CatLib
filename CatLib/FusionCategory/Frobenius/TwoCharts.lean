/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:18:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortDefect

/-! # An incidence of two components and a single transverse twist -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open External Disk.Cuts Boundary Chord Chord.Defect groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G X : Type} [Group G] [TopologicalSpace X] {J : Type} {Z : J → Type}
    [∀ j, TopologicalSpace (Z j)] (T : Transport X G) (f : ∀ j, C(Z j,X))

theorem based_component_le (o : X) (k : J) (z : Z k) (h : f k z = o) :
    ((T.pull (f k)).loops z).range ≤ walkGroup T f o := by
  subst o
  rintro _ ⟨g,rfl⟩
  change ∃ p : Path.Homotopic.Quotient _ _, Walk f p ∧ T.label p = (T.pull (f k)).label g.toPath
  induction g.toPath with | mk p => exact ⟨_,.edge k p,rfl⟩

variable {n r : ℕ} {S : Finset ℕ}
  (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "W" => bothEnds (S := S) n r

/-- The first component supplies the branch avoiding i. For the second
component we only need one loop. Both images need only be contained
in proper cuts. -/
def TwoCharts (i j : S) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (A : Bool → Type)
    (_ : ∀ k, TopologicalSpace (A k)) (_ : ∀ k, PathConnectedSpace (A k))
    (U : Transport Y (orderedMoving (n := n) r 1 S))
    (g : ∀ k, C(A k,Y)) (a : ∀ k, A k),
    g true (a true) = g false (a false) ∧
    (∀ k, ∃ face : OrderedFace n S, ((U.pull (g k)).loops (a k)).range ≤ face.cut r) ∧
    (∀ u v : S, u ≠ i → v ≠ i → W u v ∈ ((U.pull (g false)).loops (a false)).range) ∧
    W i j ∈ ((U.pull (g true)).loops (a true)).range ∧
    Nonempty (Representatives U B g)

theorem TwoCharts.joint [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    {i m j : S} (im : Gap i m) (mj : Gap m j) (charts : TwoCharts B i j) :
    JointOn (fun face : OrderedFace n S => (face.cut r).subtype) B := by
  obtain ⟨Y,ty,A,ta,pa,U,g,a,e,split,branch,loop,⟨rep⟩⟩ := charts
  intro b hb
  have loc (k) : TrivialAlong b ((U.pull (g k)).loops (a k)) := by
    obtain ⟨face,le⟩ := split k
    obtain ⟨v,hv⟩ := hb face
    exact ⟨v,fun t => hv ⟨_,le ⟨t,rfl⟩⟩⟩
  obtain ⟨v,hv⟩ := descend U B g (g false (a false)) a rep b loc
  have h : Primitive B i b v :=
    fun x y xi yi => hv ⟨_,based_component_le U g _ false (a false) rfl (branch x y xi yi)⟩
  exact h.one_short ok size hr irr im mj hb
    (hv ⟨_,based_component_le U g _ true (a true) e loop⟩)

end CatLib.Frobenius.PathGeometry
