/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:21:15 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.ComparisonMaps
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.HopfAlgebra.Opposite

/-! # Crossing a right module over the coend with an object of the fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]
    [F.Monoidal]

open MulOpposite
variable (V : FiniteModuleRep k (Coend F)ᵐᵒᵖ)

/-- Move a vector through a fiber by acting on it with the matrix coefficients. -/
def cross (X : C) : V.V ⊗[k] F.obj X →ₗ[k] F.obj X ⊗[k] V.V :=
  TensorProduct.lift {
    toFun v := (((V.eval v).comp (opLinearEquiv k).toLinearMap).lTensor (F.obj X)).comp (coact F X)
    map_add' v w := by
      have e : V.eval (v + w) = V.eval v + V.eval w := LinearMap.ext fun a => map_add (V.ρ a) v w
      apply LinearMap.ext
      intro x
      simp only [e,LinearMap.comp_apply,coact_apply,map_sum,LinearMap.lTensor_tmul,
        LinearMap.add_comp,LinearMap.add_apply,TensorProduct.tmul_add,Finset.sum_add_distrib]
    map_smul' t v := by
      have e : V.eval (t • v) = t • V.eval v := LinearMap.ext fun a => map_smul (V.ρ a) t v
      apply LinearMap.ext
      intro x
      simp only [e,LinearMap.comp_apply,coact_apply,map_sum,LinearMap.lTensor_tmul,
        LinearMap.smul_comp,LinearMap.smul_apply,TensorProduct.tmul_smul,Finset.smul_sum,RingHom.id_apply] }

theorem cross_apply (X : C) (v : V.V) (x : F.obj X) :
    cross F V X (v ⊗ₜ[k] x) = ((V.eval v).comp (opLinearEquiv k).toLinearMap).lTensor (F.obj X) (coact F X x) := rfl

theorem cross_basis {ι : Type*} [Fintype ι] (X : C) (b : Basis ι k (F.obj X))
    (v : V.V) (x : F.obj X) :
    cross F V X (v ⊗ₜ[k] x) = ∑ i, b i ⊗ₜ[k] V.ρ (MulOpposite.op (coeff F X (b.coord i) x)) v := by
  rw [cross_apply,coact_of_basis F X b,map_sum]
  simp only [LinearMap.lTensor_tmul,LinearMap.comp_apply,coe_opLinearEquiv_toLinearMap,FiniteModuleRep.eval_apply]

theorem cross_natural {X Y : C} (f : X ⟶ Y) (v : V.V) (x : F.obj X) :
    cross F V Y (v ⊗ₜ[k] (F.map f).hom x) =
      (F.map f).hom.rTensor V.V (cross F V X (v ⊗ₜ[k] x)) := by
  rw [cross_apply,cross_apply,← coact_natural,coact_apply]
  simp only [map_sum,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul]

theorem cross_unit (v : V.V) (x : F.obj (𝟙_ C)) :
    cross F V _ (v ⊗ₜ[k] x) = x ⊗ₜ[k] v := by
  rw [cross_apply,coact_unit,LinearMap.lTensor_tmul,LinearMap.comp_apply,coe_opLinearEquiv_toLinearMap,FiniteModuleRep.eval_apply,op_one,map_one]
  rfl

theorem cross_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : C) (b : Basis ι k (F.obj X)) (c : Basis κ k (F.obj Y))
    (v : V.V) (x : F.obj X) (y : F.obj Y) :
    cross F V (X ⊗ Y) (v ⊗ₜ[k] (μ F X Y).hom (x ⊗ₜ[k] y)) =
      ∑ i, ∑ j, (μ F X Y).hom (b i ⊗ₜ[k] c j) ⊗ₜ[k]
        V.ρ (MulOpposite.op (coeff F Y (c.coord j) y)) (V.ρ (MulOpposite.op (coeff F X (b.coord i) x)) v) := by
  rw [cross_basis F V _ (tensorBasis F X Y b c),Fintype.sum_prod_type]
  simp only [tensorBasis_apply,tensorBasis_coord,← coeff_mul_coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [op_mul,map_mul]
  rfl

theorem cross_product (W : FiniteModuleRep k (Coend F)ᵐᵒᵖ) {ι : Type*} [Fintype ι]
    (X : C) (b : Basis ι k (F.obj X)) (v : V.V) (w : W.V) (x : F.obj X) :
    cross F (V ⊗ W) X ((v ⊗ₜ[k] w) ⊗ₜ[k] x) =
      ∑ i, ∑ j, b j ⊗ₜ[k] (V.ρ (MulOpposite.op (coeff F X (b.coord j) (b i))) v ⊗ₜ[k]
        W.ρ (MulOpposite.op (coeff F X (b.coord i) x)) w) := by
  rw [cross_basis F _ X b,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  refine (congrArg (TensorProduct.mk k (F.obj X) (V.V ⊗[k] W.V) (b i))
    (FiniteModuleRep.tensor_ρ_apply_tmul V W (MulOpposite.op (coeff F X (b.coord i) x)) v w)).trans ?_
  change b i ⊗ₜ[k] TensorProduct.map (V.eval v) (W.eval w) (Coalgebra.comul (R:=k) (op (coeff F X (b.coord i) x))) = _
  rw [comul_op]
  change b i ⊗ₜ[k] TensorProduct.map (V.eval v) (W.eval w)
    (TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap
      (comul F (coeff F X (b.coord i) x))) = _
  rw [comul_coeff_of_basis F _ b,map_sum,map_sum,TensorProduct.tmul_sum]
  rfl

end CatLib.MatrixCoefficient
