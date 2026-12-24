/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:19:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossPlanes

/-! # A proper invariant subspace in a coherent arrangement of image planes -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Extremal

variable {S : Finset ℕ} {p q i j k x y : S} {A : Finset S}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {M : S → End ℂ W} {I : Submodule ℂ W}

variable {r : ℕ} (h : Coherent r A M I)
include h

theorem Coherent.plane_stability (hx : x ∈ A) (move : ¬ Keeps (M x) I)
    (hi : i ∈ A) (fix : Keeps (M i) I) : Keeps (M i) (motionRange M x) := by
  by_cases l : left A x
  · exact h.left_plane hx l move hi fix
  by_cases t : right A x
  · exact h.right_plane hx t move hi fix
  exact (move (h.original.middle (core_mem.mpr ⟨hx,l,t⟩))).elim

theorem Coherent.invariant :
    ∃ X : Submodule ℂ W, 0 < finrank ℂ X ∧ finrank ℂ X ≤ 3 ∧
      ∀ j ∈ A, Keeps (M j) X := by
  have a := h.original.thin
  by_cases all : ∀ j ∈ A, Keeps (M j) I
  · exact ⟨I,by rw [a.line]; decide,by rw [a.line]; decide,all⟩
  push Not at all
  obtain ⟨x,hx,mov⟩ := all
  let X := movingSpan A (motionRange M) M I
  have le : I ≤ X := (a.common x hx).trans (Finset.le_sup (Finset.mem_filter.mpr ⟨hx,mov⟩))
  have pos := Submodule.finrank_mono le
  rw [a.line] at pos
  obtain ⟨L,R,li,ri,lr,rr,cover⟩ := h.original.ends
  have sub : X ≤ L ⊔ R := by
    apply Finset.sup_le
    intro k hk
    obtain ⟨mem,m⟩ := Finset.mem_filter.mp hk
    rcases cover k mem m with e|e
    · exact e.le.trans le_sup_left
    exact e.le.trans le_sup_right
  have := a.sup_dim li ri
  refine ⟨X,pos,(Submodule.finrank_mono sub).trans (by omega),?_⟩
  exact fun _ hj => span_stable h.original.steps
    (fun _ ha move _ hi fix => h.plane_stability ha move hi fix) hj

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
