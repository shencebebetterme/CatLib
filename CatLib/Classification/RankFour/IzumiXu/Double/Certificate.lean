/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:11:08 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Elimination

/-! # Certificates for the remaining quadratic constraints -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Ninth Row

/-- An integral linear combination of quadratic equations after
substitution. As for linear rows, the multiplier is stored minus one. -/
structure Combination where
  multiple : ℕ
  weights : Row Quad

namespace Combination
variable (a : Combination) (e : Elimination) (c : Choice)

def valid (target : QRow) : Bool :=
  check (scale (const (a.multiple.succ:ℤ)) target ++ combine (e.quadratic c) a.weights)

theorem conclusion {R : Data} {η : ℂ} (h : Positioned R c η)
    (v : e.valid c) (target : QRow) (t : a.valid e c target) :
    dot (zeta R) η (product (point R)) target = 0 :=
  Row.conclusion h.roots _ _ (e.quadratic_eq h v) target a.multiple a.weights t

end Combination

/-- The two contradictions used by the elimination. They force either
the inverse vacuum to vanish or the inverse vacuum to be 3/7. -/
def obstruction (exception : Bool) : QRow :=
  if exception then [((0,1),const 7),((0,0),const (-3))] else [((0,1),const 1)]

theorem obstruction_false {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η)
    (b : Bool) (q : dot (zeta R) η (product (point R)) (obstruction b) = 0) :
    False := by
  have p : point R 0 = 1 := rfl
  have r : point R 1 = (vac R)⁻¹ := rfl
  cases b <;> norm_num [obstruction,product,p,r] at q
  · exact h.vac q
  · have e := h.inverse_square
    have a : (vac R)⁻¹ = 3 / 7 := by linear_combination q / 7
    rw [a] at e
    unfold Choice.sign at e
    split at e <;> norm_num at e

/-- A direct, independently checkable obstruction for a discrete type. -/
def Rejects (e : Elimination) (c : Choice) (b : Bool) (a : Combination) : Bool :=
  e.valid c && a.valid e c (obstruction b)

theorem Rejects.exclude {e : Elimination} {c : Choice} {b : Bool} {a : Combination}
    (t : Rejects e c b a) {R : Data} {η : ℂ} (h : Positioned R c η) : False := by
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp t
  exact obstruction_false h b (a.conclusion e c h v _ w)

end CatLib.IzumiXu.Classification.Double
