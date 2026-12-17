/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:39:14 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Coefficients

/-! # Multiplication on the coend (EGNO §5.4)

The product of coefficients is the coefficient of the tensor product.
Naturality of the tensor comparison verifies the coend relation in each
variable. We first descend in the second variable, then in the first.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal]

theorem tensorVector_natural_left {X X' : C} (f : X ⟶ X') (Y : C) (x : F.obj X) (y : F.obj Y) :
    (F.map (f ▷ Y)).hom (tensorVector F X Y x y) =
      tensorVector F X' Y ((F.map f).hom x) y :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] y)) (μ_natural_left F f Y).symm

theorem tensorVector_natural_right (X : C) {Y Y' : C} (f : Y ⟶ Y') (x : F.obj X) (y : F.obj Y) :
    (F.map (X ◁ f)).hom (tensorVector F X Y x y) =
      tensorVector F X Y' x ((F.map f).hom y) :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] y)) (μ_natural_right F X f).symm

theorem tensorForm_natural_left {X X' : C} (f : X ⟶ X') (Y : C)
    (φ : Dual k (F.obj X')) (ψ : Dual k (F.obj Y)) :
    (F.map (f ▷ Y)).hom.dualMap (tensorForm F X' Y φ ψ) =
      tensorForm F X Y ((F.map f).hom.dualMap φ) ψ := by
  apply tensorVector_ext F X Y
  intro x y
  change tensorForm F X' Y φ ψ ((F.map (f ▷ Y)).hom (tensorVector F X Y x y)) = _
  rw [tensorVector_natural_left, tensorVector_apply, tensorForm_apply, tensorForm_apply]
  rfl

theorem tensorForm_natural_right (X : C) {Y Y' : C} (f : Y ⟶ Y')
    (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y')) :
    (F.map (X ◁ f)).hom.dualMap (tensorForm F X Y' φ ψ) =
      tensorForm F X Y φ ((F.map f).hom.dualMap ψ) := by
  apply tensorVector_ext F X Y
  intro x y
  change tensorForm F X Y' φ ψ ((F.map (X ◁ f)).hom (tensorVector F X Y x y)) = _
  rw [tensorVector_natural_right, tensorVector_apply, tensorForm_apply, tensorForm_apply]
  rfl

variable [HasCoend (bifunctor F)]

local notation "Q" => Coend F

/-- Left multiplication by a single coefficient, descending the right input. -/
def mulByCoeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) : Q →ₗ[k] Q :=
  liftCoeff F (fun Y => (bilinear F (X ⊗ Y)).compl₁₂ (tensorForm F X Y φ) (tensorVector F X Y x))
    (by
      intro Y Y' f ψ y
      change coeff F (X ⊗ Y) (tensorForm F X Y φ ((F.map f).hom.dualMap ψ))
          (tensorVector F X Y x y) =
        coeff F (X ⊗ Y') (tensorForm F X Y' φ ψ) (tensorVector F X Y' x ((F.map f).hom y))
      rw [← tensorForm_natural_right, relation, tensorVector_natural_right])

theorem mulByCoeff_coeff (X Y : C) (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y))
    (x : F.obj X) (y : F.obj Y) :
    mulByCoeff F X φ x (coeff F Y ψ y) =
      bilinear F (X ⊗ Y) (tensorForm F X Y φ ψ) (tensorVector F X Y x y) := by
  simp only [mulByCoeff, liftCoeff_coeff]
  rfl

/-- Descend the remaining input to obtain a bilinear multiplication. -/
def multiplication : Q →ₗ[k] Q →ₗ[k] Q :=
  liftCoeff F (fun X => LinearMap.mk₂ k (mulByCoeff F X)
    (by intros; apply linear_ext F; intros; simp [mulByCoeff_coeff])
    (by intros; apply linear_ext F; intros; simp [mulByCoeff_coeff])
    (by intros; apply linear_ext F; intros; simp [mulByCoeff_coeff])
    (by intros; apply linear_ext F; intros; simp [mulByCoeff_coeff])) (by
      intro X X' f φ x
      apply linear_ext F
      intro Y ψ y
      change mulByCoeff F X ((F.map f).hom.dualMap φ) x (coeff F Y ψ y) =
        mulByCoeff F X' φ ((F.map f).hom x) (coeff F Y ψ y)
      rw [mulByCoeff_coeff, mulByCoeff_coeff, ← tensorForm_natural_left,
        ← tensorVector_natural_left]
      exact relation F (f ▷ Y) _ _)

instance instMul : Mul Q := ⟨fun a b => multiplication F a b⟩

/-- The product of two coefficients is the coefficient on the product fiber. -/
theorem coeff_mul_coeff (X Y : C) (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y))
    (x : F.obj X) (y : F.obj Y) :
    coeff F X φ x * coeff F Y ψ y =
      coeff F (X ⊗ Y) (tensorForm F X Y φ ψ) ((μ F X Y).hom (x ⊗ₜ[k] y)) := by
  change multiplication F _ _ = _
  simp only [multiplication, liftCoeff_coeff]
  exact mulByCoeff_coeff F X Y φ ψ x y

instance instOne : One Q := ⟨coeff F (𝟙_ C) (η F).hom ((ε F).hom (1 : k))⟩

/-- The unit coefficient uses the unit comparison of the fiber functor. -/
theorem one_eq_coeff : (1 : Q) = coeff F (𝟙_ C) (η F).hom ((ε F).hom (1 : k)) := rfl

end CatLib.MatrixCoefficient
