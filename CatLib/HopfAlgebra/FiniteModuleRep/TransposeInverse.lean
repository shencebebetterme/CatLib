/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:21:37 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TransposeMonoidal

/-! # Explicit tensor comparisons in the reverse direction -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u v
variable {k : Type u} [Field k] {A : Type v} [Ring A] [IsMulCommutative A]
variable [Bialgebra k A]
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

instance : (transposition k A).IsMonoidal := by
  unfold transposition
  let e := transposition k A
  let := e.inverseMonoidal
  exact inferInstanceAs e.IsMonoidal

theorem tensor_double (X Y : FiniteModuleRep k A) :
    (double (X ⊗ Y)).hom ≫ transpose (covectorTensor X Y).hom =
    ((double X).hom ⊗ₘ (double Y).hom) ≫
      (covectorTensor (covectors X) (covectors Y)).hom := by
  apply hom_ext
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  exact TensorProduct.ext' fun p q => rfl

theorem unit_double (k : Type u) (A : Type v) [Field k] [Ring A] [IsMulCommutative A]
    [Bialgebra k A] :
    (double (𝟙_ _)).hom ≫ transpose (covectorUnit k A).hom = (covectorUnit k A).hom := by
  apply hom_ext
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (r : k) => ?_
  exact LinearMap.ext fun (t : k) => mul_comm r t

theorem transposition_unit (k : Type u) (A : Type v) [Field k] [Ring A] [IsMulCommutative A]
    [Bialgebra k A] :
    η (transposition k A).inverse = (covectorUnit k A).hom.op := by
  let e := transposition k A
  apply e.functor.map_injective
  rw [← cancel_epi (e.counitIso.inv.app (𝟙_ _)),e.counitIso_inv_app_comp_functor_map_η_inverse]
  exact (unit_double k A).symm

theorem transposition_tensor (X Y : FiniteModuleRep k A) :
    δ (transposition k A).inverse X Y = (covectorTensor X Y).hom.op := by
  let e := transposition k A
  apply e.functor.map_injective
  rw [← cancel_epi (e.functor.map (μ e.inverse X Y)),← e.functor.map_comp,
    CategoryTheory.Functor.Monoidal.μ_δ,e.functor.map_id]
  have h := e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y
  have b : e.functor.map (covectorTensor X Y).hom.op =
      e.counitIso.hom.app (X ⊗ Y) ≫ (e.counitIso.inv.app X ⊗ₘ e.counitIso.inv.app Y) ≫
        μ e.functor _ _ := by
    rw [← cancel_epi (e.counitIso.inv.app (X ⊗ Y)),Iso.inv_hom_id_app_assoc]
    exact tensor_double X Y
  rw [b,← Category.assoc,h,Category.assoc,← Category.assoc _ _ (μ e.functor _ _),
    tensorHom_comp_tensorHom,Iso.hom_inv_id_app,Iso.hom_inv_id_app]
  erw [id_tensorHom_id,
    Category.id_comp,CategoryTheory.Functor.Monoidal.δ_μ]

end CatLib.FiniteModuleRep