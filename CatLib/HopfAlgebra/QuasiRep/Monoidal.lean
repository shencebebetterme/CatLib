/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:37:46 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Triangle
public import CatLib.HopfAlgebra.QuasiRep.Pentagon

/-! # The monoidal category of representations of a quasi-bialgebra

The choice of quasi-bialgebra structure is explicit. This lets different
coproducts and associators use the same underlying representation category.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H)

set_option backward.isDefEq.respectTransparency false

/-- Tensor product, unit and the constraints on finite-dimensional representations. -/
@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (FiniteModuleRep k H) where
  tensorObj := Q.tensor
  tensorUnit := Q.unit
  tensorHom := Q.tensorMap
  whiskerLeft X _ _ f := Q.tensorMap (𝟙 X) f
  whiskerRight f Y := Q.tensorMap f (𝟙 Y)
  associator := Q.associatorIso
  leftUnitor := Q.leftUnitorIso
  rightUnitor := Q.rightUnitorIso

/-- The monoidal category of finite-dimensional representations, with associator (5.25).
Use `letI := Q.monoidalCategory` to select it locally. -/
@[instance_reducible] def monoidalCategory : MonoidalCategory (FiniteModuleRep k H) := by
  letI := Q.monoidalStruct
  exact MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => FiniteModuleRep.hom_ext (id_tensorHom_id X.V Y.V))
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f g h i =>
      FiniteModuleRep.hom_ext (tensorHom_comp_tensorHom f.hom g.hom h.hom i.hom))
    (associator_naturality := Q.associatorIso_naturality)
    (leftUnitor_naturality := by
      intro X Y f
      refine FiniteModuleRep.hom_ext ?_
      change (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ f.hom) ≫ (λ_ Y.V).hom = (λ_ X.V).hom ≫ f.hom
      simp)
    (rightUnitor_naturality := by
      intro X Y f
      refine FiniteModuleRep.hom_ext ?_
      change (f.hom ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ (ρ_ Y.V).hom = (ρ_ X.V).hom ≫ f.hom
      simp)
    (pentagon := Q.associatorIso_pentagon)
    (triangle := Q.associatorIso_triangle)

end CatLib.QuasiBialgebra
