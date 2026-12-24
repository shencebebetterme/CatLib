/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:03:17 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurVacuum
public import CatLib.TensorCategory.Condensation.SchurModel
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct

/-! # The regular representation and its tensor square
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory MonoidalPreadditive MonoidalLinear Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A]
    {I B : Type*} [Fintype I] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    {E : Coordinates I A} {s : ScalarUnit C} {frob : IsBimoduleComultiplication (dagger μ[A])}
    {P : FusionBialgebra I B} (M : Model E s frob P)

open scoped TensorProduct
namespace Model

def operator : B ≃ₗ[ℂ] (A ⟶ A) :=
  M.comparison.toAlgEquiv.toLinearEquiv.trans (fourier frob).symm

theorem operator_fourier (x : I → ℂ) : M.operator (P.fourier x) = E.eval x := by
  change (fourier frob).symm (M.comparison _) = _
  rw [M.transform,LinearEquiv.symm_apply_apply]

theorem operator_product (x y : B) :
    M.operator (x*y) = convolution (M.operator x) (M.operator y) := by
  change (fourier frob).symm (M.comparison _) = _
  rw [map_mul]
  rfl

theorem operator_star (x : B) : M.operator (star x) = reflect frob (M.operator x) := by
  change (fourier frob).symm (M.comparison _) = _
  rw [map_star]
  rfl

theorem operator_dual (x y : B) :
    M.operator (P.dualConvolution x y) = M.operator x ≫ M.operator y := by
  obtain ⟨x,rfl⟩ := P.fourier.surjective x
  obtain ⟨y,rfl⟩ := P.fourier.surjective y
  rw [FusionBialgebra.dualConvolution,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    M.operator_fourier,M.operator_fourier,M.operator_fourier,mul_comm,E.mul]

def action : B →ₗ[ℂ] (A ⊗ A ⟶ A ⊗ A) where
  toFun x := coact (M.operator x)
  map_add' x y := by
    simp only [map_add,coact,add_whiskerRight,whiskerLeft_add,Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' c x := by
    simp only [map_smul,coact,smul_whiskerRight,whiskerLeft_smul,Linear.smul_comp,
      Linear.comp_smul,RingHom.id_apply]

theorem action_mul (x y : B) : M.action (x * y) = M.action y ≫ M.action x := by
  change coact (M.operator _) = _
  rw [M.operator_product,coact_mul]
  rfl

theorem action_star (x : B) : M.action (star x) = dagger (M.action x) := by
  change coact (M.operator _) = _
  rw [M.operator_star,coact_star]
  rfl

theorem action_trace (x : B) :
    P.trace x = scalar s (vacuum A ≫ M.action x ≫ dagger (vacuum A)) := by
  rw [M.trace]
  exact trace_vacuum s (M.operator x)

local notation "T" => A ⊗ A
def tensorAction : B ⊗[ℂ] B →ₗ[ℂ] ((T) ⊗ (T) ⟶ (T) ⊗ (T)) :=
  (TensorProduct.lift (tensorHomLinear₂ ℂ T T T T)).comp (TensorProduct.map M.action M.action)

theorem tensorAction_tmul (x y : B) :
    M.tensorAction (x ⊗ₜ[ℂ] y) = M.action x ⊗ₘ M.action y := rfl

theorem tensorAction_mul (x y : B ⊗[ℂ] B) :
    M.tensorAction (x * y) = M.tensorAction y ≫ M.tensorAction x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul z w =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,M.tensorAction_tmul,M.action_mul,
        M.action_mul,M.tensorAction_tmul,M.tensorAction_tmul,tensorHom_comp_tensorHom]
    | add z w h k => rw [mul_add,map_add,h,k,map_add,Preadditive.add_comp]
  | add z w h k => rw [add_mul,map_add,h,k,map_add,Preadditive.comp_add]

theorem tensorAction_star (v : B ⊗[ℂ] B) :
    M.tensorAction (star v) = dagger (M.tensorAction v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.star_tmul,M.tensorAction_tmul,M.action_star,M.action_star,
      M.tensorAction_tmul,tensor_dagger]
  | add v w h k => rw [star_add,map_add,h,k,map_add,dagger_add]

end Model

end CatLib.QuantumSchur
