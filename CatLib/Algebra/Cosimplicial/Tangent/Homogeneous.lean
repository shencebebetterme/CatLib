/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:56:45 +08:00
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Basic


/-! # Bundling the two graded algebras

Both cochains and cohomology have multiplication with arbitrary
identifications of the total degree. Turn such operations into an
algebra on the direct sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open scoped DirectSum
open GradedMonoid

/-- Multiplication in every bidegree, allowing an explicit output index. -/
structure Homogeneous (R : Type*) [CommRing R] where
  part : ℕ → ModuleCat.{u} R
  unit : part 0
  mul : ∀ {i j k}, i+j=k → part i →ₗ[R] part j →ₗ[R] part k
  left : ∀ {i} (x : part i), mul (Nat.zero_add i) unit x = x
  right : ∀ {i} (x : part i), mul (Nat.add_zero i) x unit = x
  assoc : ∀ {a b c} (x : part a) (y : part b) (z : part c),
    mul (Nat.add_assoc a b c) (mul rfl x y) z = mul rfl x (mul rfl y z)

namespace Homogeneous
variable (P : Homogeneous.{u} R) {i j k : ℕ}

/-- The carrier in each degree. -/
abbrev piece (i : ℕ) := ↥(P.part i)

theorem mk_mul (e : i+j=k) (x : P.part i) (y : P.part j) :
    GradedMonoid.mk (A := P.piece) (i+j) (P.mul rfl x y) = .mk k (P.mul e x y) := by
  subst k
  rfl

instance : GOne P.piece where
  one := P.unit

instance : GMul P.piece where
  mul x y := P.mul rfl x y

instance : DirectSum.GRing P.piece where
  mul_zero x := map_zero (P.mul rfl x)
  zero_mul {i j} x := DFunLike.congr_fun (map_zero (P.mul (rfl : i+j=i+j))) x
  mul_add x y z := map_add (P.mul rfl x) y z
  add_mul x y z := DFunLike.congr_fun (map_add (P.mul rfl) x y) z
  one_mul := by
    rintro ⟨i,x⟩
    exact (P.mk_mul (Nat.zero_add i) P.unit x).trans (congrArg (GradedMonoid.mk i) (P.left x))
  mul_one := by
    rintro ⟨i,x⟩
    exact congrArg (GradedMonoid.mk i) (P.right x)
  mul_assoc := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    exact (P.mk_mul (Nat.add_assoc a b c) (P.mul rfl x y) z).trans
      (congrArg (GradedMonoid.mk (a+(b+c))) (P.assoc x y z))
  natCast n := n • P.unit
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • P.unit
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := by simp


theorem left_smul (r : R) (x : P.part i) :
    GradedMonoid.mk (A := P.piece) 0 (r • P.unit) * .mk i x = .mk i (r • x) := by
  refine (P.mk_mul (Nat.zero_add i) (r • P.unit) x).trans ?_
  rw [map_smul, LinearMap.smul_apply, P.left]

theorem right_smul (r : R) (x : P.part i) :
    GradedMonoid.mk (A := P.piece) i x * .mk 0 (r • P.unit) = .mk i (r • x) := by
  refine (P.mk_mul (Nat.add_zero i) x (r • P.unit)).trans ?_
  rw [map_smul, P.right]

instance : DirectSum.GAlgebra R P.piece where
  toFun := {
    toFun r := r • P.unit
    map_zero' := zero_smul _ _
    map_add' r s := add_smul r s P.unit }
  map_one := one_smul _ _
  map_mul r s := by
    change GradedMonoid.mk (A := P.piece) 0 ((r*s) • P.unit) =
      GradedMonoid.mk 0 (r • P.unit) * GradedMonoid.mk 0 (s • P.unit)
    rw [P.left_smul, mul_smul]
  commutes := fun r ⟨_,x⟩ => (P.left_smul r x).trans (P.right_smul r x).symm
  smul_def := fun r ⟨_,x⟩ => (P.left_smul r x).symm

/-- The direct sum, with the given multiplication. -/
abbrev total := ⨁ i, P.piece i

/-- Include a homogeneous element. -/
abbrev inc (i : ℕ) := DirectSum.lof R ℕ P.piece i

theorem inc_mul (e : i+j=k) (x : P.part i) (y : P.part j) :
    P.inc i x * P.inc j y = P.inc k (P.mul e x y) :=
  (DirectSum.of_mul_of (A := P.piece) x y).trans (DirectSum.of_eq_of_gradedMonoid_eq (P.mk_mul e x y))

theorem inc_unit : P.inc 0 P.unit = 1 := rfl

end Homogeneous

end CatLib.Cosimplicial.Tangent
