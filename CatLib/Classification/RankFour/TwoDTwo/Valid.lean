/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:17:45 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Codes
public import CatLib.Classification.RankFour.TwoDTwo.Colors
public import CatLib.Classification.RankFour.TwoDTwo.AngleOrder

/-! # A realized ordered spectrum satisfies the finite search conditions -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

namespace Spectrum
open TwelfthRoot
open scoped Classical

variable {M : Matrices} {t : ℂ} {X : Spectrum}


namespace Matches
variable (u : X.Matches M t)
include u

theorem ordered_pair (z : M.Sorted t) (g : Bool) : X.orderedPair g = true := by
  by_cases q : X.color (g,false) = X.color (g,true)
  · have v : M.χ (g,false) = M.χ (g,true) := by
      rw [← u.slide,← u.slide,χ,χ,q]
    have a := z g v
    rwa [orderedPair,q,bne_self_eq_false,Bool.false_or,decide_eq_true_eq,
      ← Matrices.index_phase (X.angle (g,false)),← Matrices.index_phase (X.angle (g,true)),
      u.angle,u.angle]
  simp [orderedPair,q]

theorem valid (o : M.Oriented) (z : M.Sorted t) : X.valid = true := by
  rw [Spectrum.valid,u.admissible o,u.ordered_pair z,u.ordered_pair z]
  rfl

end Matches
end Spectrum
end CatLib.RankFour.TwoDTwo
