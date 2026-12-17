/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:10 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldConjugation

/-! # The central element and fourth antipode in a quasitriangular Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
local notation "S" => antipode k (A := H)
local notation "u" => q.drinfeldUnit

/-- The antipode sends an invertible element to an invertible element. -/
def antipodeOfUnit (a : Hˣ) : Hˣ where
  val := S a.val
  inv := S a.inv
  val_inv := by rw [← antipode_mul_antidistrib, a.inv_val, antipode_one]
  inv_val := by rw [← antipode_mul_antidistrib, a.val_inv, antipode_one]

local notation "v" => antipodeOfUnit (k := k) (u)

/-- Applying S to the inner formula for S² gives the second conjugator. -/
theorem antipode_sq_conjugate_inverse (x : H) : S (S x) = (v).inv * x * (v).val := by
  let a := q.antipode_bijective.inverse x
  have h := congrArg (S) (q.antipode_sq_conjugate a)
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib] at h
  simpa only [a, q.antipode_bijective.antipode_inverse, mul_assoc, antipodeOfUnit] using h

/-- The central unit z = u S(u) of 8.9.5(vi). -/
def centralDrinfeldUnit : Hˣ := (u) * (v)

theorem centralDrinfeldUnit_commutes (x : H) : Commute q.centralDrinfeldUnit.val x := by
  have rev (y : H) : (v).val * (u).val * y = y * ((v).val * (u).val) := by
    have e := (q.antipode_sq_conjugate y).symm.trans (q.antipode_sq_conjugate_inverse y)
    have t := congrArg (fun b => (v).val * b * (u).val) e
    simpa [mul_assoc] using t
  have e := rev (u).val
  have c : (v).val * (u).val = (u).val * (v).val := by
    have t := congrArg (fun z => z * (u).inv) e
    simpa [mul_assoc] using t
  change (u).val * (v).val * x = x * ((u).val * (v).val)
  rw [← c]
  exact rev x

/-- The unit g = u⁻¹ S(u). -/
def drinfeldG : Hˣ := (u)⁻¹ * (v)

theorem antipode_fourth (x : H) : S (S (S (S x))) = q.drinfeldG.inv * x * q.drinfeldG.val := by
  rw [q.antipode_sq_conjugate_inverse (S (S x)), q.antipode_sq_conjugate x]
  change _ = ((v).inv * (u).val) * x * ((u).inv * (v).val)
  simp only [mul_assoc]

end CatLib.QuasitriangularStructure
