/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:30:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperFrame
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Tensor products of homogeneous bases

The product basis identifies the reduced space of a tensor product
with the tensor product of the reduced spaces. In these coordinates
a tensor of homogeneous vectors is computed using the specified
trivialization of the square of the odd line.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace SuperFrame
open OddLine Preadditive MonoidalPreadditive
open scoped TensorProduct

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [SymmetricCategory C] [MonoidalPreadditive C] {L X Y Z : C} (u : OddLine L)
    (P : SuperFrame L X) (Q : SuperFrame L Y)

/-- The product basis, with parity equal to the sum of the parities. -/
def tensor : SuperFrame L (X ⊗ Y) where
  ι := P.ι × Q.ι
  degree j := P.degree j.1 ^^ Q.degree j.2
  i j := (u.mulIso _ _).inv ≫ (P.i j.1 ⊗ₘ Q.i j.2)
  p j := (P.p j.1 ⊗ₘ Q.p j.2) ≫ (u.mulIso _ _).hom
  retract j := by
    rw [Category.assoc,tensorHom_comp_tensorHom_assoc,P.retract,Q.retract]
    simp
  orth j l h := by
    rw [Category.assoc,tensorHom_comp_tensorHom_assoc]
    by_cases e : j.1 = l.1
    · have ne : j.2 ≠ l.2 := fun q => h (Prod.ext e q)
      simp [Q.orth _ _ ne]
    · simp [P.orth _ _ e]
  total := by
    simp only [Category.assoc,Iso.hom_inv_id_assoc,tensorHom_comp_tensorHom,
      Fintype.sum_prod_type,← tensor_sum,← sum_tensor,P.total,Q.total,id_tensorHom_id]

variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
    {K : Type*} [Field K] [Algebra k K] (t : UnitCharacter k C K)
    {a b : Bool}

/-- Reading a curried array with column index first as a product-indexed array. -/
def uncurry (I J : Type) (K : Type*) [Field K] :
    (J → I → K) ≃ₗ[K] (I × J → K) where
  toFun f j := f j.2 j.1
  invFun g j i := g (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical identification for the product frame. -/
def productEquiv (K : Type*) [Field K] :
    ((P.ι → K) ⊗[K] (Q.ι → K)) ≃ₗ[K] ((P.tensor u Q).ι → K) :=
  TensorProduct.piScalarRight K K (P.ι → K) Q.ι ≪≫ₗ uncurry _ _ K

variable [CharZero k]

theorem productEquiv_coords (x : line L a ⟶ X) (y : line L b ⟶ Y) :
    P.productEquiv u Q K (P.coords u t x ⊗ₜ[K] Q.coords u t y) =
      (P.tensor u Q).coords u t ((u.mulIso a b).inv ≫ (x ⊗ₘ y)) := by
  rw [productEquiv,LinearEquiv.trans_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  funext j
  change Q.coords u t y j.2 * P.coords u t x j.1 =
    u.eval t (((u.mulIso a b).inv ≫ (x ⊗ₘ y)) ≫
      (P.p j.1 ⊗ₘ Q.p j.2) ≫ (u.mulIso _ _).hom)
  rw [Category.assoc,tensorHom_comp_tensorHom_assoc,u.eval_tensor,mul_comm]
  rfl

/-- Tensor map in any target frame. -/
def tensorEquiv (R : SuperFrame L Z) (e : X ⊗ Y ≅ Z) :
    ((P.ι → K) ⊗[K] (Q.ι → K)) ≃ₗ[K] (R.ι → K) :=
  P.productEquiv u Q K ≪≫ₗ (P.tensor u Q).equiv u t R e

theorem tensorEquiv_coords (R : SuperFrame L Z) (e : X ⊗ Y ≅ Z)
    (x : line L a ⟶ X) (y : line L b ⟶ Y) :
    P.tensorEquiv u Q t R e (P.coords u t x ⊗ₜ[K] Q.coords u t y) =
      R.coords u t ((u.mulIso a b).inv ≫ (x ⊗ₘ y) ≫ e.hom) := by
  rw [tensorEquiv,LinearEquiv.trans_apply,productEquiv_coords,equiv_coords,Category.assoc]

/-- Unit map in any target frame. -/
def unitEquiv (e : 𝟙_ C ≅ X) : K ≃ₗ[K] (P.ι → K) :=
  (LinearEquiv.funUnique Unit K K).symm ≪≫ₗ
    (unit L e).equiv u t P (Iso.refl X)

theorem unitEquiv_one (e : 𝟙_ C ≅ X) :
    P.unitEquiv u t e 1 = P.coords u t (a := false) e.hom := by
  have h : (LinearEquiv.funUnique Unit K K).symm 1 =
      (unit L e).coords u t ((unit L e).i ()) := by
    rw [coords_i]
    funext j
    cases j
    simp
  rw [unitEquiv,LinearEquiv.trans_apply,h]
  exact ((unit L e).equiv_coords u t P (Iso.refl X) ((unit L e).i ())).trans
    (congrArg (P.coords u t (a := false)) (Category.comp_id e.hom))

end SuperFrame
end CatLib
