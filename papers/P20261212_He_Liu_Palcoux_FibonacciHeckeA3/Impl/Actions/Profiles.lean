/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Catalog
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Regular

/-! # Internal end profiles of the ten actions in Theorem 6.1 -/

@[expose] public section

namespace CatLib.MoritaClassification.Actions.Model

/-- The internal end multiplicities in the order of `word`. At rank two these
depend only on length. The second row is the object `B₄` of Theorem 6.1. -/
def profile : Model → Fin 24 → ℕ
  | .r2 => ![1, 0,0,0, 1,1,1,1,1, 1,1,1,1,1,1, 2,2,2,2,2, 3,3,3, 5]
  | .r4 => ![1, 0,0,0, 0,1,0,0,0, 1,1,0,0,1,1, 1,1,1,2,1, 1,1,1, 3]
  | .r6 => ![1, 0,0,0, 0,1,0,0,0, 0,0,0,0,0,0, 0,0,0,1,0, 0,0,0, 1]
  | .r8 => ![1, 0,0,0, 1,0,1,0,0, 1,0,0,0,0,0, 0,0,0,0,0, 0,0,0, 0]
  | .r8' => ![1, 0,0,0, 0,0,0,1,1, 0,0,0,0,1,0, 0,0,0,0,0, 0,0,0, 0]
  | .r10 => ![1, 0,0,0, 0,0,0,0,0, 0,0,0,0,0,0, 0,0,0,1,0, 0,1,0, 0]
  | .r12 => ![1, 0,0,0, 0,1,0,0,0, 0,0,0,0,0,0, 0,0,0,0,0, 0,0,0, 0]
  | .r16 => ![1, 0,0,0, 0,0,0,0,0, 1,0,0,0,0,0, 0,0,0,0,0, 0,0,0, 0]
  | .r16' => ![1, 0,0,0, 0,0,0,0,0, 0,0,0,0,1,0, 0,0,0,0,0, 0,0,0, 0]
  | .r24 => ![1, 0,0,0, 0,0,0,0,0, 0,0,0,0,0,0, 0,0,0,0,0, 0,0,0, 0]

/-- The three summands used in the categorical proof of Theorem 9.1 are
precisely the minimum diagonal of the rank-ten action. -/
theorem support_eq_profile : Regular.support = r10.profile := by
  funext i
  revert i
  decide +kernel

theorem profile_unit (r : Model) : r.profile 0 = 1 := by cases r <;> rfl

end CatLib.MoritaClassification.Actions.Model
