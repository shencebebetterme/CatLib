/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:04:04 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEight.Reconstruction
public import CatLib.Classification.RankFive.AdjointEight.Solution

/-! # The vacuum entry classifies normalized rigid solutions up to vertex gauges -/

@[expose] public section
namespace CatLib.RankFive.AdjointEight
open FSymbol Five Cube
set_option maxHeartbeats 1000000

variable {P Q : Data}

theorem Fixed.eq_of_vacuum (h : Fixed P) (k : Fixed Q) (r : Rigid P) (s : Rigid Q)
    (e : c P = c Q) : P.F = Q.F := by
  have a := h.solved r
  have b' := k.solved s
  apply h.unique k s
  simp only [coordinates,List.forall_mem_cons]
  refine ⟨?_,e,?_,?_,?_,?_,?_,?_,?_,by simp⟩
  · exact a.middle.trans ((congrArg (fun u : ℂ => (1-u)/2) e).trans b'.middle.symm)
  · exact (h.v_eq r).trans (e.trans (k.v_eq s).symm)
  · exact a.left.trans ((congrArg (· - 1) e).trans b'.left.symm)
  · exact a.center.trans (e.trans b'.center.symm)
  · exact a.right.trans ((congrArg (1 - ·) e).trans b'.right.symm)
  · exact a.lower.trans ((congrArg (1 - ·) e).trans b'.lower.symm)
  · exact a.corner.trans ((congrArg (fun u : ℂ => 1-2*u) e).trans b'.corner.symm)
  · exact a.sign.trans b'.sign.symm

theorem vacuum_rescale (P : Data) (g : Gauge) (u : UnitalGauge 0 g) :
    c (P.rescale g u) = c P := by
  change gauge g P.F 1 1 1 1 0 0 = P.F 1 1 1 1 0 0
  simp [gauge,(u 1).1,(u 1).2]

theorem Rigid.quadratic (r : Rigid P) : c P ^ 2 - 3 * c P + 1 = 0 := by
  obtain ⟨g,u,h⟩ := r.fixed_gauge
  rw [← vacuum_rescale P g u]
  exact (h.solved (r.rescale g u)).quadratic

/-- A common vacuum entry is sufficient even when every trivalent basis was chosen
independently. -/
theorem Rigid.matching (r : Rigid P) (s : Rigid Q) (e : c P = c Q) :
    ∃ g j : Gauge, UnitalGauge 0 g ∧ UnitalGauge 0 j ∧ gauge g P.F = gauge j Q.F := by
  obtain ⟨g,u,h⟩ := r.fixed_gauge
  obtain ⟨j,v,k⟩ := s.fixed_gauge
  refine ⟨g,j,u,v,h.eq_of_vacuum k (r.rescale g u) (s.rescale j v) ?_⟩
  rw [vacuum_rescale,vacuum_rescale,e]

end CatLib.RankFive.AdjointEight
