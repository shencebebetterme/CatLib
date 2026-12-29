/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:59:21 +08:00
-/
module

public import CatLib.Classification.RankFive.LPR12.Coordinates

/-!
# A complete gauge invariant for the dimension-twelve rule

At either of the two mutually dual labels, the product of two scalar
associator coefficients is invariant under vertex rescaling. It equals
the remaining parameter of the normalized data. Hence the choice of one
of the two labels does not affect the invariant.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.LPR12
open FSymbol Five
set_option maxHeartbeats 1000000

/-- The vertex factors in this length-two product cancel. -/
def phase (F : Symbol) (i : Label) := F i i i i 4 4 * F i 4 i 1 i i

theorem phase_gauge (F : Symbol) (g : Gauge) (i : Label) :
    phase (gauge g F) i = phase F i := by
  simp only [phase,gauge,Units.val_mul,Units.val_inv_eq_inv_val]
  field_simp

namespace Fixed
variable {P : Data} (h : Fixed P)
include h

theorem first : phase P.F 2 = D P := by
  change P.val 222244 * P.val 242122 = _
  rw [h.entry 222244 (0,0,0,0) (by decide +kernel),
    h.entry 242122 (0,0,0,-3) (by decide +kernel)]
  simp [monomial]
  field_simp [D_ne P]
  rw [show 4 = 2*2 by decide,pow_mul,h.phase_sq]
  norm_num

theorem second : phase P.F 3 = D P := by
  change P.val 333344 * P.val 343133 = _
  rw [h.entry 333344 (0,0,0,1) (by decide +kernel),
    h.entry 343133 (0,0,0,0) (by decide +kernel)]
  simp [monomial]

theorem unique {Q : Data} (k : Fixed Q) (e : D P = D Q) : P.F = Q.F := by
  funext a b c d x y
  rw [← P.val_tag,← Q.val_tag]
  rcases complete a b c d x y with hz|hz|hm
  · rw [hz]
    rfl
  · rw [hz,h.exceptional,k.exceptional]
  · rw [h.coordinates _ hm,k.coordinates _ hm]
    simp only [monomial,h.A_eq,h.B_eq,h.C_eq,k.A_eq,k.B_eq,k.C_eq,e]

end Fixed

theorem phase_eq (P : Data) : phase P.F 3 = phase P.F 2 := by
  obtain ⟨g,u,h⟩ := fixed_gauge P
  rw [← phase_gauge P.F g,← phase_gauge P.F g 2]
  exact h.second.trans h.first.symm

theorem phase_sq (P : Data) : phase P.F 2 ^ 2 = -1 := by
  obtain ⟨g,u,h⟩ := fixed_gauge P
  rw [← phase_gauge P.F g]
  change phase (P.rescale g u).F 2 ^ 2 = -1
  rw [h.first,h.phase_sq]

theorem phase_iff (P Q : Data) : phase P.F 2 = phase Q.F 2 ↔
    ∃ g h : Gauge, UnitalGauge 0 g ∧ UnitalGauge 0 h ∧ gauge g P.F = gauge h Q.F := by
  constructor
  · intro e
    obtain ⟨g,u,p⟩ := fixed_gauge P
    obtain ⟨j,v,q⟩ := fixed_gauge Q
    refine ⟨g,j,u,v,p.unique q ?_⟩
    rw [← p.first,← q.first]
    exact (phase_gauge P.F g 2).trans (e.trans (phase_gauge Q.F j 2).symm)
  · rintro ⟨g,j,_,_,e⟩
    rw [← phase_gauge P.F g,← phase_gauge Q.F j,e]

end CatLib.RankFive.LPR12
