/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:52:57 +08:00
-/
import CatLib.Models.NearGroupFour.Parameters

/-! # Common exact coefficient arithmetic of the two order-four rows -/

open CatLib.NearGroupFour CatLib.NearGroupFour.Coeff

example (s : Shape) : ((arithmetic s).symbols s).Evaluation value 4 := evaluation s

example (s : Shape) (x y : R) (p q : Fin 8) :
    (arithmetic s).times ((arithmetic s).rot p.val x) ((arithmetic s).rot q.val y) =
      (arithmetic s).rot (p + q).val ((arithmetic s).times x y) :=
  (rotate s).times p q x y

example (s : Shape) : dimension * value (arithmetic s).halfU ^ 2 = 4 := by
  rw [halfU_sq,dimension_invDim]

example (s : Shape) (x : R) :
    value ((arithmetic s).conj x) = star (value x) := (star_value s x).symm

example : value (scalar .cyclic 1) = oddCoefficient (-1) ∧
    value (scalar .cyclic 3) = oddCoefficient 1 := cyclic_odd

example : value (scalar .klein 3) = 2 := klein_values.2.2
