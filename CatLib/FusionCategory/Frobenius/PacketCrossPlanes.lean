/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:18:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMovingSpan
public import CatLib.FusionCategory.Frobenius.PacketSharp

/-! # Control of both orientations under a crossing twist -/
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

variable {E : S → Submodule ℂ W} {P Q : S → End ℂ W}

/-- The same line works before and after every interior chord twist. -/
structure Coherent (r : ℕ) (A : Finset S) (M : S → End ℂ W) (I : Submodule ℂ W) : Prop where
  original : Sharp r A M I
  twist : ∀ a ∈ A, ∀ b ∈ A, a < b → Sharp r A (recut r M a b) I

variable {r : ℕ}

omit [FiniteDimensional ℂ W] in
theorem recut_at (M : S → End ℂ W) (r : ℕ) (h : x < y) :
    recut r M x y x = M x ∧ recut r M x y y = M y := by
  simp [recut,h.ne]

omit [FiniteDimensional ℂ W] in
theorem recut_between (M : S → End ℂ W) (r : ℕ) (a : x < j) (b : j < y) (v : W) :
    recut r M x y j v = M x (back r M y (M j (back r M x (M y v)))) := by
  rw [recut,ite_eq_right (a.trans b).ne,ite_eq_left ⟨a,b⟩]
  rfl

omit [FiniteDimensional ℂ W] in
theorem recut_back {P' : S → Submodule ℂ W} (s : Steps M (back r M) E)
    (s' : Steps (recut r M y x) (back r (recut r M y x)) P') (a : y < j) (b : j < x) (v : W) :
    back r (recut r M y x) j v = back r M x (M y (back r M j (M x (back r M y v)))) := by
  let z := back r M x (M y (back r M j (M x (back r M y v))))
  have eq : recut r M y x j z = v := by
    unfold z
    rw [recut_between M r a b,s.pq,s.qp,s.pq,s.qp,s.pq]
  exact (congrArg (back r (recut r M y x) j) eq.symm).trans (s'.qp j z)

theorem Sharp.ends (g : Sharp r A M I) :
    ∃ L R : Submodule ℂ W, I ≤ L ∧ I ≤ R ∧ finrank ℂ L ≤ 2 ∧ finrank ℂ R ≤ 2 ∧
      ∀ x ∈ A, ¬ Keeps (M x) I → motionRange M x = L ∨ motionRange M x = R := by
  have a := g.thin
  have big := a.large
  have pos := Finset.card_pos.mp (show 0 < A.card by omega)
  have lo := Finset.min'_mem A pos
  have hi := Finset.max'_mem A pos
  refine ⟨_,_,a.common _ lo,a.common _ hi,a.rank _ lo,a.rank _ hi,?_⟩
  intro x hx move
  by_cases l : left A x
  · exact .inl (plane_before a g.steps hx move lo (g.earlier lo hx (A.min'_le x hx)
      (fun t => (ends_separate big l t).false)))
  by_cases t : right A x
  · exact .inr (plane_before a g.steps.flip hx (fun m => move (g.steps.keeps_iff.mpr m)) hi
      (g.later hi hx (A.le_max' x hx) (fun u => (ends_separate big u t).false)))
  exact (move (g.middle (core_mem.mpr ⟨hx,l,t⟩))).elim

theorem Sharp.other (g : Sharp r A M I) (hx : x ∈ A) (move : ¬ Keeps (M x) I) :
    ∃ F : Submodule ℂ W, I ≤ F ∧ finrank ℂ F ≤ 2 ∧
      ∀ k ∈ A, ¬ Keeps (M k) I → motionRange M k ≤ motionRange M x ∨ motionRange M k ≤ F := by
  obtain ⟨L,R,li,ri,lr,rr,cover⟩ := g.ends
  rcases cover x hx move with e|e
  · exact ⟨R,ri,rr,fun k hk m => (cover k hk m).imp (fun a => (a.trans e.symm).le) Eq.le⟩
  exact ⟨L,li,lr,fun k hk m => (cover k hk m).symm.imp (fun a => (a.trans e.symm).le) Eq.le⟩

variable (h : Coherent r A M I)
include h

theorem Coherent.left_plane (hx : x ∈ A) (l : left A x) (move : ¬ Keeps (M x) I)
    (hi : i ∈ A) (fix : Keeps (M i) I) : Keeps (M i) (motionRange M x) := by
  have big := h.original.thin.large
  refine preserve_plane h.original.thin h.original.steps hx move (h.original.other hx move)
    (fun _ m => h.original.middle m) (· < ·) lt_trichotomy
    (fun _ m => left_lt l m) ?_ ?_ hi fix
  · exact fun _ m lt => h.original.earlier m hx lt.le
      (fun t => (ends_separate big l t).false)
  intro j hj y hy xj jy deep v hv
  have enough : ¬ right A j := by
    rcases deep with a|a
    · exact (core_mem.mp a).2.2
    exact fun t => (lt_right t a).not_ge jy.le
  have u := (h.twist x hx y hy (xj.trans jy)).earlier hx hj xj.le enough v hv
  rwa [recut_between M r xj jy,motionRange,(recut_at M r (xj.trans jy)).1] at u

theorem Coherent.right_plane (hx : x ∈ A) (l : right A x) (move : ¬ Keeps (M x) I)
    (hi : i ∈ A) (fix : Keeps (M i) I) : Keeps (M i) (motionRange M x) := by
  have big := h.original.thin.large
  obtain ⟨F,fi,fr,cover⟩ := h.original.other hx move
  have s := h.original.steps
  apply s.keeps_iff.mpr
  refine preserve_plane h.original.thin s.flip hx (fun g => move (s.keeps_iff.mpr g))
    ⟨F,fi,fr,fun k hk m => cover k hk (fun z => m (s.keeps_iff.mp z))⟩
    (fun _ m => s.keeps_iff.mp (h.original.middle m)) (fun a b => b < a)
    (fun a b => (lt_trichotomy b a).imp_right (Or.imp_left Eq.symm)) (fun _ m => lt_right l m) ?_ ?_ hi (s.keeps_iff.mp fix)
  · exact fun _ m lt => h.original.later m hx lt.le
      (fun t => (ends_separate big t l).false)
  intro j hj y hy jx yj deep v hv
  change j < x at jx
  change y < j at yj
  have enough : ¬ left A j := by
    rcases deep with a|a
    · exact (core_mem.mp a).2.1
    exact fun t => (left_lt t a).not_ge yj.le
  have data := h.twist y hy x hx (yj.trans jx)
  have u := data.later hx hj jx.le enough v hv
  rwa [recut_back s data.steps yj jx,motionRange,(recut_at M r (yj.trans jx)).2] at u

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
