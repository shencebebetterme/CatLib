/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:13:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Outer
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Inner
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Second
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Associators and third cohomology of the identity
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
open CatLib.Cosimplicial
variable (s : Aut (three (ofMonoidal C) (𝟭 C)))

/-- With the composition convention of `Aut`, the pentagon gives the cycle
in the inverse of the quotient coordinates. -/
theorem cycle_three : Cycle (automorphisms (𝟭 C)) (threeAut (𝟭 C) s⁻¹) ↔
    ThreeCycle (ofMonoidal C) s := by
  erw [cycle_three_iff, ternary_face0, ternary_face2, ternary_face4, ternary_face3,
    ternary_face1, ← map_mul, ← map_mul, ← map_mul, (fourAut (𝟭 C)).injective.eq_iff,
    ← threeCycle_inv_iff, inv_inv]

theorem gauge_three_iff (t : Aut (three (ofMonoidal C) (𝟭 C))) :
    Cosimplicial.Gauge (automorphisms (𝟭 C)) (threeAut (𝟭 C) s⁻¹) (threeAut (𝟭 C) t⁻¹) ↔
    Twisting.Gauge (odd (ofMonoidal C)) (even (ofMonoidal C)) s t := by
  unfold Cosimplicial.Gauge Twisting.Gauge
  erw [(twoAut (𝟭 C)).surjective.exists]
  refine exists_congr fun c => ?_
  have h (A : CosimplicialObject GrpCat) (x : A.obj ⦋2⦌) :
      product A (evens 2) x = A.δ 0 x * A.δ 2 x ∧
      product A (odds 2) x = A.δ 3 x * A.δ 1 x := by
    change A.δ 0 x * (A.δ 2 x * 1) = _ ∧ A.δ 3 x * (A.δ 1 x * 1) = _
    simp only [mul_one, and_self]
  erw [(h _ _).1, (h _ _).2, binary_face0, binary_face2, binary_face3, binary_face1,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, (threeAut (𝟭 C)).injective.eq_iff,
    eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, eq_comm]
  rfl

variable (C)

/-- The quotient of ternary solutions as an orbit set of the cosimplicial group. -/
def thirdEquiv : hThree (ofMonoidal C) ≃ Cohomology (aut_commutative_id C) (le_refl 2) :=
  Quotient.congr (Equiv.subtypeEquiv ((Equiv.inv _).trans (threeAut (𝟭 C)).toEquiv)
    (fun x => (cycle_three x).symm)) fun x y => (gauge_three_iff x.val y.val).symm

/-- Davydov §4. Associators for the same tensor bifunctor up to equivalence
through the identity functor, computed by the tensor nerve. -/
def formsEquiv : Forms (ofMonoidal C) ≃ Cohomology (aut_commutative_id C) (le_refl 2) :=
  (hThreeEquiv (ofMonoidal C)).trans (thirdEquiv C)

end Low

end CatLib.TensorNerve
