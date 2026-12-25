/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:10:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Unary
public import Mathlib.RingTheory.Bialgebra.GroupLike


/-! # Degree one of the multiplicative bar complex
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial

theorem groupLike_iff (a : Hˣ) :
    IsGroupLikeElem k a.val ↔ comul (R := k) a.val = a.val ⊗ₜ[k] a.val := by
  refine ⟨fun h => h.comul_eq_tmul_self, fun h => ⟨?_,h⟩⟩
  have e := rTensor_counit_comul (R := k) a.val
  rw [h] at e
  have t : counit (R := k) a.val • a.val = (1 : k) • a.val :=
    congrArg (TensorProduct.lid k H) e
  rw [Algebra.smul_def, one_smul] at t
  have q := congrArg (· * a.inv) t
  rw [mul_assoc, a.val_inv, mul_one] at q
  exact (Bialgebra.algebraMap_injective H) (q.trans (map_one _).symm)

/-- Invertible grouplike elements. In a bialgebra the unit condition matters. -/
def groupLikes (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] : Subgroup Hˣ where
  carrier := {a | IsGroupLikeElem k a.val}
  one_mem' := IsGroupLikeElem.one
  mul_mem' := IsGroupLikeElem.mul
  inv_mem' := IsGroupLikeElem.unitsInv

/-- Unary coordinates on units. -/
def unaryUnit (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] :
    Hˣ ≃* (units (algebra k H)).obj ⦋1⦌ := Units.mapEquiv (unary k H).toMulEquiv

theorem unary_cycle (a : Hˣ) :
    Cycle (units (algebra k H)) (unaryUnit k H a) ↔ IsGroupLikeElem k a.val := by
  rw [cycle_one_iff, groupLike_iff]
  have e (x y : (power k H 2)ˣ) : x = y ↔ x.val = y.val :=
    ⟨congrArg Units.val, Units.ext⟩
  rw [e]
  change (algebra k H).δ 0 (unary k H a.val) * (algebra k H).δ 2 (unary k H a.val) =
    (algebra k H).δ 1 (unary k H a.val) ↔ _
  rw [unary_product, unary_one]
  exact (binary k H).injective.eq_iff.trans eq_comm

variable (k H)

theorem groupComm : GroupCommutativeTo 1 (units (algebra k H)) :=
  CommutativeTo.units (commutative k H)

def unaryCycles : groupLikes k H ≃* cycles (groupComm k H) (m := 1) (le_refl 1) where
  toEquiv := Equiv.subtypeEquiv (unaryUnit k H).toEquiv (fun x => (unary_cycle x).symm)
  map_mul' x y := Subtype.ext (map_mul (unaryUnit k H) x.val y.val)

/-- Both faces out of degree zero are the same scalar map. -/
theorem boundary_bot :
    (boundary (groupComm k H) (m := 0) (le_refl 1)).range = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [boundary_apply]
  change ((units (algebra k H)).δ 0 x * 1) * ((units (algebra k H)).δ 1 x * 1)⁻¹ = 1
  rw [mul_one, mul_one, mul_inv_eq_one]
  exact Units.ext ((constant_face (k := k) (H := H) 0 (x : kˣ).val).trans (constant_face (k := k) 1 x.val).symm)

/-- The degree-one cohomology group of the bar units. -/
def hOne : CohomologyGroup (groupComm k H) (m := 0) (le_refl 1) ≃* groupLikes k H :=
  (QuotientGroup.quotientMulEquivOfEq (boundary_bot k H)).trans
    (QuotientGroup.quotientBot.trans (unaryCycles k H).symm)

/-- Davydov §8, the first cohomology of the forgetful functor. -/
def powerHOne : CohomologyGroup (group_one_commutative U) (m := 0) (le_refl 1) ≃*
    groupLikes k H :=
  ((groupComparison k H).quotient (groupComm k H)
    (group_one_commutative U) (m := 0) (le_refl 1) (le_refl 1)).symm.trans (hOne k H)

end CatLib.ModuleObjects.Diagonal.Bar
