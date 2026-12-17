/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:41:14 +08:00
-/
module

public import CatLib.GroupTheory.PSLPrimeLinear
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Realizing the affine action in special linear groups

Select a basis only when passing from the coordinate-free action to
SLₙ. The shear identities are valid in every such basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.PSLPrime

open Module Matrix
open scoped MatrixGroups commutatorElement

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {n r : ℕ}

section Matrices
variable (β : Basis (Fin n) F V)

/-- A linear map of determinant one in the chosen basis. -/
def matrixOf (L : End F V) (h : LinearMap.det L = 1) : SL(n,F) :=
  ⟨LinearMap.toMatrix β β L, by rw [LinearMap.det_toMatrix, h]⟩

/-- Interpret the matrix as an endomorphism of the original space. -/
def act : SL(n,F) →* End F V where
  toFun g := (LinearMap.toMatrixAlgEquiv β).symm g.val
  map_one' := by simp
  map_mul' x y := by rw [Matrix.SpecialLinearGroup.coe_mul, map_mul]

theorem act_injective : Function.Injective (act β) :=
  fun _ _ h => Subtype.ext ((LinearMap.toMatrixAlgEquiv β).symm.injective h)

@[simp] theorem act_matrixOf (L : End F V) (h : LinearMap.det L = 1) :
    act β (matrixOf β L h) = L :=
  (LinearMap.toMatrixAlgEquiv β).symm_apply_apply L

end Matrices

variable [Finite F] (β : Basis (Fin n) F (Space F E r))

/-- Translation by a in homogeneous coordinates. -/
def translation (a : E) : SL(n,F) :=
  matrixOf β (upper F r a) (det_additive F _ (upper_zero F r) (upper_add F r) a)

/-- Shear in the opposite direction. -/
def opposite (l : E →ₗ[F] F) : SL(n,F) :=
  matrixOf β (lower r l) (det_additive F _ (lower_zero F r) (lower_add r) l)

theorem translation_zero : translation β 0 = 1 := by
  apply act_injective β
  rw [translation, act_matrixOf, upper_zero, map_one]

theorem translation_add (a b : E) :
    translation β (a+b) = translation β a * translation β b := by
  apply act_injective β
  simp only [translation, map_mul, act_matrixOf, upper_add]

theorem translation_inv (a : E) : (translation β a)⁻¹ = translation β (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← translation_add, add_neg_cancel, translation_zero]

theorem opposite_inv (l : E →ₗ[F] F) : (opposite β l)⁻¹ = opposite β (-l) := by
  apply inv_eq_of_mul_eq_one_right
  apply act_injective β
  simp only [map_mul, map_one, opposite, act_matrixOf, ← lower_add, add_neg_cancel, lower_zero]

theorem translation_ne {a : E} (ha : a ≠ 0) : translation β a ≠ 1 := by
  intro e
  have h := congrArg (act β) e
  rw [translation, act_matrixOf, map_one] at h
  have t := congrArg Prod.fst (LinearMap.congr_fun h (0,1,0))
  exact ha (by simpa [upper] using t)

/-- The rank-one commutator relation, upstairs in SL. -/
theorem translation_commutator {a b : E} {l : E →ₗ[F] F} (ha : l a = 0) (hb : l b = 1) :
    ⁅⁅translation β a, opposite β l⁆, translation β b⁆ = translation β a := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
    commutatorElement_def, translation_inv, opposite_inv]
  apply act_injective β
  simp only [map_mul, translation, opposite, act_matrixOf]
  exact shear_identity r ha hb

variable {p : ℕ} (hp : p.Prime) (cop : ¬ p ∣ Nat.card F - 1) (T : Sylow p Eˣ)

/-- Multiplication by the Sylow subgroup on the field summand. -/
def torus : T →* SL(n,F) where
  toFun t := matrixOf β (dilation F r E t) (det_dilation F r hp cop T t)
  map_one' := by
    apply act_injective β
    simp
  map_mul' t s := by
    apply act_injective β
    simp

theorem torus_scale (t : T) (a : E) :
    torus β hp cop T t * translation β a =
      translation β ((t : Eˣ) * a) * torus β hp cop T t := by
  apply act_injective β
  simp only [map_mul, torus, MonoidHom.coe_mk, OneHom.coe_mk, translation, act_matrixOf]
  exact scale F r t a

end CatLib.PSLPrime
