/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:49:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Unary
public import CatLib.Algebra.Cosimplicial.Tangent.Lie
public import CatLib.Algebra.Cosimplicial.Tangent.HComparison
public import Mathlib.RingTheory.Bialgebra.Primitive


/-! # Primitive elements and the additive cohomology of the forgetful functor

The degree-zero differential vanishes. In degree one the cycle condition
is precisely primitivity and the cup product of two primitives is their
ordinary pure tensor in bar coordinates.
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
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "B" => algebra k H
open CatLib.Cosimplicial.Tangent

theorem unary_primitive (a : H) :
    unary k H a ∈ Z (B) 1 ↔ Bialgebra.IsPrimitiveElem k a := by
  rw [one_cycle_iff, unary_zero, unary_two, unary_one]
  erw [← (binary k H).map_add,
    (binary k H).injective.eq_iff, eq_comm, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]

theorem zero_d (a : (B).obj ⦋0⦌) : d (B) 0 a = 0 := by
  rw [d_zero, constant_face, constant_face, sub_self]

variable (k H) in
/-- A derivation in bar coordinates consists of a single primitive element. -/
def primitiveCycles : skewPrimitive k (1 : H) 1 ≃ₗ[k] Z (B) 1 :=
  LinearEquiv.ofSubmodules (unary k H).toLinearEquiv _ _ (by
    ext y
    obtain ⟨a,rfl⟩ := (unary k H).surjective y
    change (unary k H).toLinearEquiv a ∈ _ ↔ _
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, unary_primitive]
    rfl)

theorem primitiveCycles_val (a : skewPrimitive k (1 : H) 1) :
    (primitiveCycles k H a).val = unary k H a.val := rfl

variable (k H) in
def primitiveClasses : skewPrimitive k (1 : H) 1 ≃ₗ[k] Tangent.H (B) 1 :=
  (primitiveCycles k H).trans (LinearEquiv.ofBijective (cls (B) 1) (by
    refine ⟨?_, cls_surjective _ _⟩
    intro x y e
    obtain ⟨a,ha⟩ := (cls_eq (B) 0 x y).mp e
    rw [zero_d] at ha
    exact Subtype.ext (sub_eq_zero.mp ha.symm).symm))

variable (k H) in
/-- Tangent cohomology in actual tuple coordinates. -/
def primitiveEquiv : skewPrimitive k (1 : H) 1 ≃ₗ[k] Tangent.H (powerAlgebra U k) 1 :=
  (primitiveClasses k H).trans ((powerComparison k H).cohomology 1)

theorem primitive_cup (a b : skewPrimitive k (1 : H) 1) :
    (cupZ (B) rfl (primitiveCycles k H a) (primitiveCycles k H b)).val =
      binary k H (a.val ⊗ₜ[k] b.val) := by
  rw [cupZ_val, primitiveCycles_val, primitiveCycles_val, cup_first, unary_two, unary_zero]
  exact ((binary k H).map_mul _ _).symm.trans (by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl)

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k H) in
/-- Primitive elements with their commutator bracket. -/
def primitiveLie : LieSubalgebra k H where
  toSubmodule := skewPrimitive k (1 : H) 1
  lie_mem' hx hy := Bialgebra.IsPrimitiveElem.commutator hx hy

variable (k H) in
/-- Identification of infinitesimal tensor automorphisms with the Lie
algebra of primitives, including the bracket. -/
def primitiveLieEquiv :
    letI := lieRing (one_commutative U k)
    letI := lieAlgebra (one_commutative U k)
    primitiveLie k H ≃ₗ⁅k⁆ Tangent.H (powerAlgebra U k) 1 := by
  letI := lieRing (one_commutative U k)
  letI := lieAlgebra (one_commutative U k)
  let e := powerComparison k H
  let h : CommutativeTo 1 (powerAlgebra U k) := one_commutative U k
  let f : primitiveLie k H → derivations h :=
    fun a => e.cycles 1 (primitiveCycles k H a)
  refine { (show primitiveLie k H ≃ₗ[k] _ from primitiveEquiv k H) with
    map_lie' := ?_ }
  intro a b
  have p (z : primitiveLie k H) : primitiveEquiv k H z = project h (f z) :=
    e.cohomology_cls (primitiveCycles k H z)
  change primitiveEquiv k H _ = ⁅primitiveEquiv k H _, primitiveEquiv k H _⁆
  rw [p, p, p, ← project_lie]
  apply congrArg (project h)
  apply Subtype.ext
  change e.app ⦋1⦌ (unary k H (a.val * b.val - b.val * a.val)) =
    e.app ⦋1⦌ (unary k H a.val) * e.app ⦋1⦌ (unary k H b.val) -
    e.app ⦋1⦌ (unary k H b.val) * e.app ⦋1⦌ (unary k H a.val)
  erw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]

end CatLib.ModuleObjects.Diagonal.Bar
