/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:01:52 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ScalarProjective
public import CatLib.CategoryTheory.Homological.AugmentedHochschild
public import Mathlib.Algebra.Module.Bimodule

/-! # Modules over the enveloping algebra as internal bimodules

Both algebras and the coefficient module may be infinitely generated.
The base is an arbitrary commutative ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
variable (k A B : Type u) [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
local notation "R" => A ⊗[k] Bᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A
local notation "b₀" => algebraObject k B

/-- The left and right actions are restriction along the two inclusions. -/
def ofModule (M : ModuleCat.{u} (R)) : Bimod (a₀) (b₀) where
  X := (U).obj M
  actLeft := ModuleCat.ofHom (TensorProduct.lift
    (((RestrictScalars.lsmul k (R) M).comp Algebra.TensorProduct.includeLeft).toLinearMap))
  actRight := ModuleCat.ofHom (TensorProduct.lift
    ((((RestrictScalars.lsmul k (R) M).comp Algebra.TensorProduct.includeRight).toLinearMap.comp
      (MulOpposite.opLinearEquiv k).toLinearMap).flip))
  one_actLeft := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext' (M := k) (N := (U).obj M)
    intro r m
    change (algebraMap k A r ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show M from m) =
      algebraMap k (R) r • (show M from m)
    rfl
  actRight_one := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext' (M := (U).obj M) (N := k)
    intro m r
    change ((1 : A) ⊗ₜ[k] (algebraMap k Bᵐᵒᵖ r)) • (show M from m) =
      algebraMap k (R) r • (show M from m)
    rw [← Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.includeRight.commutes]
  left_assoc := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold (M := A) (N := A) (P := (U).obj M)
    intro x y m
    change ((x * y) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show M from m) =
      (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (y ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show M from m)
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  right_assoc := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold' (M := (U).obj M) (N := B) (P := B)
    intro m x y
    change ((1 : A) ⊗ₜ[k] MulOpposite.op (x*y)) • (show M from m) =
      ((1 : A) ⊗ₜ[k] MulOpposite.op y) • ((1 : A) ⊗ₜ[k] MulOpposite.op x) • (show M from m)
    rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, MulOpposite.op_mul]
  middle_assoc := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold (M := A) (N := (U).obj M) (P := B)
    intro x m y
    change ((1 : A) ⊗ₜ[k] MulOpposite.op y) • (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show M from m) =
      (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 : A) ⊗ₜ[k] MulOpposite.op y) • (show M from m)
    simp only [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem left_apply (M : ModuleCat.{u} (R)) (x : A) (m : M) :
    (ofModule k A B M).actLeft.hom (x ⊗ₜ[k] (show (U).obj M from m)) =
      (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • m := rfl

theorem right_apply (M : ModuleCat.{u} (R)) (m : M) (y : B) :
    (ofModule k A B M).actRight.hom ((show (U).obj M from m) ⊗ₜ[k] y) =
      ((1 : A) ⊗ₜ[k] MulOpposite.op y) • m := rfl

/-- Restriction of the action along both inclusions. -/
def toBimodule : ModuleCat.{u} (R) ⥤ Bimod (a₀) (b₀) where
  obj := ofModule k A B
  map {M N} f :=
    { hom := (U).map f
      left_act_hom := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext' (M := A) (N := (U).obj M)
        intro x m
        exact f.hom.map_smul (x ⊗ₜ[k] (1 : Bᵐᵒᵖ)) m
      right_act_hom := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext' (M := (U).obj M) (N := B)
        intro m y
        exact f.hom.map_smul ((1 : A) ⊗ₜ[k] MulOpposite.op y) m }
  map_id _ := rfl
  map_comp _ _ := rfl

end CatLib.Enveloping
