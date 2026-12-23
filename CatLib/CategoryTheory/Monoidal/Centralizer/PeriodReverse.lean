/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:13:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Period
public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braiding periods and reversed tensor products -/

public section
namespace CatLib.BraidingPeriod
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

private theorem inverse_power {R : Type*} [Ring R] {x y : R} (a : x*y = 1) (b : y*x = 1)
    (n m : ℕ) (e : (x^n - 1)^m = 0) : (y^n - 1)^m = 0 := by
  have c : Commute y x := b.trans a.symm
  have u : y^n*x^n = 1 := by rw [← c.mul_pow, b, one_pow]
  have eq : y^n - 1 = (-y^n)*(x^n - 1) := by rw [mul_sub, neg_mul, u, mul_one]; abel
  have d : Commute (-y^n) (x^n - 1) :=
    ((c.pow_left n).pow_right n).neg_left.sub_right (.one_right _)
  rw [eq, d.mul_pow, e, mul_zero]

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

section
variable [Preadditive C] [BraidedCategory C]

/-- Inversion preserves the same uniform nilpotence index. -/
theorem reverse_iff (n m : ℕ) :
    Holds C n m ↔ (letI := reverseBraiding C; Holds C n m) := by
  have t (X Y : C) : crossing X Y * End.of (doubleBraiding X Y).hom = 1 :=
    End.ext (doubleBraiding X Y).hom_inv_id
  have u (X Y : C) : End.of (doubleBraiding X Y).hom * crossing X Y = 1 :=
    End.ext (doubleBraiding X Y).inv_hom_id
  exact ⟨fun e X Y => inverse_power (t X Y) (u X Y) n m (e X Y),
    fun e X Y => inverse_power (u X Y) (t X Y) n m (e X Y)⟩

variable [Preadditive D] [BraidedCategory D] [HasBinaryProducts C] [HasBinaryProducts D]

theorem braided_iff (F : C ⥤ D) [F.Braided] [F.IsEquivalence] (n m : ℕ) :
    Holds C n m ↔ Holds D n m := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let : F.asEquivalence.functor.Braided := inferInstanceAs F.Braided
  let := F.asEquivalence.inverseMonoidal
  let := inverseBraided F.asEquivalence
  have : F.asEquivalence.inverse.Additive :=
    Functor.additive_of_preserves_binary_products F.asEquivalence.inverse
  exact ⟨reflect F.asEquivalence.inverse, reflect F⟩
end

variable [Preadditive (Center C)] [Preadditive (Center D)]
  [HasBinaryProducts (Center C)] [HasBinaryProducts (Center D)]

/-- A tensor equivalence out of the reversed category inverts the center
braiding and thus leaves every uniform period test unchanged. -/
theorem center_reverse_iff (F : Cᴹᵒᵖ ⥤ D) [F.Monoidal] [F.IsEquivalence] (n m : ℕ) :
    Holds (Center C) n m ↔ Holds (Center D) n m := by
  refine (reverse_iff n m).trans ?_
  let := reverseBraiding (Center C)
  let := CenterOpposite.braided (C := C)
  exact braided_iff (CenterOpposite.functor C ⋙ FusionCenter.mapEquivalence F) n m

end CatLib.BraidingPeriod
