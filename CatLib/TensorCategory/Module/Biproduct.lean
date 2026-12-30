/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:41:36 +08:00
-/
module

public import CatLib.CategoryTheory.Biproducts.Tuple
public import CatLib.TensorCategory.Module.AdjointLineator
public import CatLib.TensorCategory.Module.Tuple

/-! # Biproducts as module functors

The diagonal tuple functor is a module functor. Its left adjoint gets
a strong lineator by rigidity, without auxiliary choices of exactness
data for the action.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory Limits MonoidalCategory

/-- Summation of tuples in a module category with the indicated biproducts. -/
def biproduct (C I M : Type*) [Category* C] [MonoidalCategory C] [LeftRigidCategory C]
    [Category* M] [HasZeroMorphisms M] [HasBiproductsOfShape I M]
    [MonoidalLeftAction C M] : ModuleFunctor C (I → M) M where
  toFunctor := Pi.biproductFunctor I M
  linear := by
    let F := ModuleFunctor.pi' (fun _ : I => ModuleFunctor.id C M)
    letI : (Functor.pi' fun _ : I => 𝟭 M).LeftLinear C := F.linear
    exact ModuleAdjunction.leftAdjointLinear (C := C) (Pi.biproductAdjunction I M)

end CatLib.ModuleFunctor
