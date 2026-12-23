/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:22:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Crossing

/-! # Compatibility of the coend crossing with tensor products in both variables -/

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

local notation "Q" => Coend F
variable (V : FiniteModuleRep k (Coend F))

variable (X : C) (M : Type u) [AddCommGroup M] [Module k M]

def move : V.V ⊗[k] (F.obj X ⊗[k] M) →ₗ[k] F.obj X ⊗[k] (V.V ⊗[k] M) :=
  (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
    (cross F V X).rTensor M ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap

theorem move_basis {ι : Type*} [Fintype ι] (b : Basis ι k (F.obj X))
    (v : V.V) (x : F.obj X) (m : M) :
    move F V X M (v ⊗ₜ[k] (x ⊗ₜ[k] m)) =
      ∑ i, b i ⊗ₜ[k] (V.ρ (coeff F X (b.coord i) x) v ⊗ₜ[k] m) := by
  change TensorProduct.assoc k _ _ _ (cross F V X (v ⊗ₜ[k] x) ⊗ₜ[k] m) = _
  rw [cross_basis F V X b,TensorProduct.sum_tmul,map_sum]
  rfl

theorem move_natural {Y : C} (f : X ⟶ Y) (v : V.V) (x : F.obj X) (m : M) :
    move F V Y M (v ⊗ₜ[k] ((F.map f).hom x ⊗ₜ[k] m)) =
      (F.map f).hom.rTensor _ (move F V X M (v ⊗ₜ[k] (x ⊗ₜ[k] m))) := by
  change TensorProduct.assoc k _ _ _ (cross F V Y (v ⊗ₜ[k] (F.map f).hom x) ⊗ₜ[k] m) =
    (F.map f).hom.rTensor _ (TensorProduct.assoc k _ _ _ (cross F V X (v ⊗ₜ[k] x) ⊗ₜ[k] m))
  rw [cross_natural,cross_basis F V X (finBasis k (F.obj X))]
  simp only [map_sum,LinearMap.rTensor_tmul,TensorProduct.sum_tmul,TensorProduct.assoc_tmul]

theorem move_unit (v : V.V) (m : M) :
    move F V (𝟙_ C) M (v ⊗ₜ[k] ((ε F).hom 1 ⊗ₜ[k] m)) =
      (ε F).hom 1 ⊗ₜ[k] (v ⊗ₜ[k] m) := by
  change TensorProduct.assoc k _ _ _ (cross F V (𝟙_ C) (v ⊗ₜ[k] (ε F).hom 1) ⊗ₜ[k] m) = _
  rw [cross_unit]
  rfl

/-- The lineator on a tensor product is the composite of the two lineators. -/
theorem move_tensor [IsMulCommutative (Coend F)] (Y : C)
    (v : V.V) (x : F.obj X) (y : F.obj Y) (m : M) :
    move F V (X ⊗ Y) M (v ⊗ₜ[k] ((μ F X Y).hom (x ⊗ₜ[k] y) ⊗ₜ[k] m)) =
      (μ F X Y).hom.rTensor _ ((TensorProduct.assoc k _ _ _).symm
        ((move F V Y M).lTensor _ (move F V X (F.obj Y ⊗[k] M)
          (v ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] m)))))) := by
  let b := finBasis k (F.obj X)
  let c := finBasis k (F.obj Y)
  change TensorProduct.assoc k _ _ _ (cross F V (X ⊗ Y) (v ⊗ₜ[k] (μ F X Y).hom (x ⊗ₜ[k] y)) ⊗ₜ[k] m) = _
  rw [cross_tensor F V X Y b c,move_basis F V X _ b]
  simp only [TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul,move_basis F V Y M c,TensorProduct.tmul_sum,
    TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul]

theorem move_product (W : FiniteModuleRep k (Coend F))
    (v : V.V) (w : W.V) (x : F.obj X) (m : M) :
    (TensorProduct.assoc k _ _ _).toLinearMap.lTensor (F.obj X)
        (move F (V ⊗ W) X M ((v ⊗ₜ[k] w) ⊗ₜ[k] (x ⊗ₜ[k] m))) =
      move F V X (W.V ⊗[k] M) (v ⊗ₜ[k] move F W X M (w ⊗ₜ[k] (x ⊗ₜ[k] m))) := by
  let b := finBasis k (F.obj X)
  change (TensorProduct.assoc k _ _ _).toLinearMap.lTensor (F.obj X)
    (TensorProduct.assoc k _ _ _ (cross F (V ⊗ W) X ((v ⊗ₜ[k] w) ⊗ₜ[k] x) ⊗ₜ[k] m)) = _
  rw [cross_product F V W X b,move_basis F W X M b]
  simp only [TensorProduct.sum_tmul,map_sum,TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul,move_basis F V X _ b,TensorProduct.tmul_sum]
  rfl

end CatLib.MatrixCoefficient
