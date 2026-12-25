/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:20:54 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.ReadCuts

/-! # Failure of the printed nonabelian gauge relation to preserve cocycles

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), Proposition 2(3).
Use a one-commutative cosimplicial algebra over the integers. At degree two
the two ordered face products of the proposed coboundary differ already
in their coefficient at the word `(1,a,a)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace Obstruction
open Words MonoidAlgebra
open L

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem defect :
    (image 0 * image 2 - image 3 * image 1).coeff (e,a,a) = 2 := by
  simp only [image, part, one_def, add_mul, sub_mul, mul_add, mul_sub, single_mul_single,
    coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_single, Finsupp.single_apply]
  rfl

theorem not_cycle : ¬Cycle A moved := by
  intro h
  have e := (cycle_two_iff A moved).mp h
  have k := congrArg (fun x : A.obj ⦋3⦌ => project x.val) e
  change project ((A.δ 0 moved).val * (A.δ 2 moved).val) =
    project ((A.δ 3 moved).val * (A.δ 1 moved).val) at k
  rw [map_mul, map_mul, project_moved, project_moved, project_moved, project_moved] at k
  have z := defect
  rw [k, sub_self, coeff_zero, Finsupp.zero_apply] at z
  contradiction

/-- Proposition 2(3) fails for the two displayed orders, even at `n = 1`, `m = 2`. -/
theorem counterexample : CommutativeTo 1 E ∧ GroupCommutativeTo 1 A ∧
    Cycle A (1 : A.obj ⦋2⦌) ∧ Related A 1 moved ∧ ¬Cycle A moved :=
  ⟨one_commutative ℤ L, CommutativeTo.units (one_commutative ℤ L), cycle_one _ _, related, not_cycle⟩

end Obstruction

end CatLib.Cosimplicial
