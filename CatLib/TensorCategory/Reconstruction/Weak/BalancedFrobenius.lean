/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:15:44 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.BalancedOplax

/-! # From a bimodule tensor functor to a separable Frobenius functor

The mixed identities hold because multiplication on a balanced product
is linear for the two outer actions. These are precisely the diagrams
needed for the weak coproduct of the unit in EGNO (7.84).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*} [Category* C]
    [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.LaxMonoidal]

namespace BimoduleTensor

variable (B : BimoduleTensor R F) (s : FrobeniusSystem k R)
    {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)

theorem frobenius (X Y Z : C) :
    B.split s X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z =
      μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫ B.split s X (Y ⊗ Z) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v z
  obtain ⟨t,rfl⟩ := B.surjective X Y v
  induction t using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, TensorProduct.add_tmul, map_add, map_add, h, h']
  | tmul x y =>
    change (μ F Y Z).hom.lTensor (F.obj X) (TensorProduct.assoc k (F.obj X) (F.obj Y)
        (F.obj Z) ((B.split s X Y).hom.rTensor (F.obj Z) (fiberMul F x y ⊗ₜ[k] z))) =
      (B.split s X (Y ⊗ Z)).hom ((F.map (α_ X Y Z).hom).hom (fiberMul F (fiberMul F x y) z))
    rw [mul_assoc, LinearMap.rTensor_tmul, split_mul, split_mul, TensorProduct.sum_tmul]
    simp only [map_sum, B.left_mul]
    rfl

theorem frobenius_inv (X Y Z : C) :
    F.obj X ◁ B.split s Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫ μ F X Y ▷ F.obj Z =
      μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫ B.split s (X ⊗ Y) Z := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x v
  obtain ⟨t,rfl⟩ := B.surjective Y Z v
  induction t using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, TensorProduct.tmul_add, map_add, map_add, h, h']
  | tmul y z =>
    change (μ F X Y).hom.rTensor (F.obj Z) ((TensorProduct.assoc k (F.obj X) (F.obj Y)
        (F.obj Z)).symm ((B.split s Y Z).hom.lTensor (F.obj X) (x ⊗ₜ[k] fiberMul F y z))) =
      (B.split s (X ⊗ Y) Z).hom ((F.map (α_ X Y Z).inv).hom (fiberMul F x (fiberMul F y z)))
    rw [mul_assoc_inv, LinearMap.lTensor_tmul, split_mul, split_mul, TensorProduct.tmul_sum]
    simp only [map_sum, B.right_mul]
    rfl

/-- Inserting the Frobenius tensor makes the composite to vector spaces
a separable Frobenius monoidal functor. -/
theorem isSeparableFrobenius :
    letI := B.oplax s
    IsSeparableFrobenius F :=
  letI := B.oplax s
  ⟨B.split_μ s, B.frobenius s, B.frobenius_inv s⟩

end BimoduleTensor
end CatLib
