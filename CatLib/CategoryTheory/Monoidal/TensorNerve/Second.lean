/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:10:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Binary
public import CatLib.Algebra.Cosimplicial.Preservation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Second cohomology of a monoidal functor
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
variable (F : C ⥤ D) [F.Monoidal]

theorem gauge_two_iff (s t : Aut (two (ofMonoidal D) F)) :
    Cosimplicial.Gauge (automorphisms F) (twoAut F s) (twoAut F t) ↔
    Twisting.Gauge (outside (ofMonoidal D) F) (merge (comparison (inferInstance : F.Monoidal))) s t := by
  unfold Cosimplicial.Gauge Twisting.Gauge
  erw [(oneAut F).surjective.exists]
  refine exists_congr fun c => ?_
  have h (A : CosimplicialObject GrpCat) (x : A.obj ⦋1⦌) :
      product A (evens 1) x = A.δ 0 x * A.δ 2 x ∧ product A (odds 1) x = A.δ 1 x := by
    change A.δ 0 x * (A.δ 2 x * 1) = _ ∧ A.δ 1 x * 1 = _
    simp only [mul_one, and_self]
  erw [(h _ _).1, (h _ _).2, face10, face12, face11, ← map_mul, ← map_mul, ← map_mul,
    (twoAut F).injective.eq_iff, ← outside_eq]

/-- Tensorators modulo gauge, computed in the cosimplicial group. -/
def secondEquiv : hTwo (comparison (inferInstance : F.Monoidal)) ≃
    Cohomology (aut_commutative F) (le_refl 1) :=
  Quotient.congr (Equiv.subtypeEquiv (twoAut F).toEquiv (fun x => (cycle_two F x).symm))
    fun x y => (gauge_two_iff F x.val y.val).symm

/-- Davydov §4, including the unit comparison and monoidal natural isomorphisms. -/
def structuresEquiv : Quotient (unitalSetoid F) ≃ Cohomology (aut_commutative F) (le_refl 1) :=
  (unitalEquiv (inferInstance : F.Monoidal)).trans (secondEquiv F)

end Low

end CatLib.TensorNerve
