/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:46:01 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Coefficients
public import CatLib.Algebra.Cosimplicial.Map


/-! # The kernel of reduction on units

Every unit has a unique factorization as an infinitesimal unit times
the constant lift of its reduction. Conjugation acts on coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open TrivSqZeroExt

variable (E : CosimplicialObject (AlgCat.{u} R)) {I J : SimplexCategory}

/-- The element 1 + εx. -/
def exp (x : E.obj I) : (units (extend E)).obj I where
  val := ((1 : E.obj I),x)
  inv := ((1 : E.obj I),-x)
  val_inv := by
    apply TrivSqZeroExt.ext
    · exact one_mul _
    · change 1 * -x + x * 1 = 0
      simp
  inv_val := by
    apply TrivSqZeroExt.ext
    · exact one_mul _
    · change 1 * x + -x * 1 = 0
      simp

/-- The coefficient of ε. -/
def coeff (a : (units (extend E)).obj I) : E.obj I := TrivSqZeroExt.snd a.val

@[simp] theorem coeff_exp (x : E.obj I) : coeff E (exp E x) = x := rfl

@[simp] theorem reduce_exp (x : E.obj I) : (reduce E).app I (exp E x) = 1 :=
  Units.ext rfl

@[simp] theorem scale_exp (r : R) (x : E.obj I) :
    (scale E r).app I (exp E x) = exp E (r • x) := Units.ext rfl

@[simp] theorem exp_zero : exp E (0 : E.obj I) = 1 := Units.ext rfl

theorem exp_add (x y : E.obj I) : exp E (x+y) = exp E x * exp E y := by
  apply Units.ext
  refine TrivSqZeroExt.ext (one_mul _).symm ?_
  change x+y = 1*y+x*1
  rw [one_mul, mul_one, add_comm]

theorem exp_neg (x : E.obj I) : exp E (-x) = (exp E x)⁻¹ := Units.ext rfl

theorem exp_injective : Function.Injective (exp E (I := I)) :=
  (show Function.LeftInverse (coeff E) (exp E (I := I)) from coeff_exp E).injective

theorem map_exp (f : I ⟶ J) (x : E.obj I) :
    (units (extend E)).map f (exp E x) = exp E (E.map f x) := by
  apply Units.ext
  exact TrivSqZeroExt.ext (map_one (E.map f).hom) rfl

theorem exp_coeff {a : (units (extend E)).obj I} (e : (reduce E).app I a = 1) :
    exp E (coeff E a) = a :=
  Units.ext (TrivSqZeroExt.ext (congrArg Units.val e.symm) rfl)

theorem factor (a : (units (extend E)).obj I) :
    ∃ x : E.obj I, a = exp E x * (lift E).app I ((reduce E).app I a) := by
  let b := (lift E).app I ((reduce E).app I a)
  have h : (reduce E).app I (a * b⁻¹) = 1 := by
    rw [map_mul, map_inv, show (reduce E).app I b = _ from reduce_lift E _, mul_inv_cancel]
  exact ⟨coeff E (a*b⁻¹), by rw [exp_coeff E h, inv_mul_cancel_right]⟩

theorem conjugate (a : (E.obj I)ˣ) (x : E.obj I) :
    (lift E).app I a * exp E x =
      exp E (a.val * x * (a⁻¹).val) * (lift E).app I a := by
  apply Units.ext
  apply TrivSqZeroExt.ext
  · exact (mul_one _).trans (one_mul _).symm
  · change a.val * x + 0 * 1 = 1 * 0 + a.val * x * (a⁻¹).val * a.val
    rw [zero_mul, add_zero, mul_zero, zero_add, mul_assoc (a.val * x), Units.inv_mul, mul_one]

end CatLib.Cosimplicial.Tangent
