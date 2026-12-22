/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:01:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.TensorCategory.Module.AlgebraExtension

/-! # Evaluating a translation square on the regular module -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)
    {X Y : C}
local notation "m" => regular A.X

/-- An arrow from a translate of the regular module is a generalized element. -/
def element (X : C) : (X ⊙ₗ m ⟶ m) ≃ (X ⟶ A.X) :=
  (rightModuleMonad A.X).adj.homEquiv X (m)

theorem element_symm (f : X ⟶ A.X) :
    ((element A X).symm f).f = f ▷ A.X ≫ μ[A.X] := by
  rw [element,Monad.adj,Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem element_pre (f : X ⟶ Y) (g : Y ⟶ A.X) :
    (element A X).symm (f ≫ g) = f ⊵ₗ m ≫ (element A Y).symm g := by
  apply Monad.Algebra.Hom.ext
  change _ = (f ⊗ₘ 𝟙 A.X) ≫ ((element A Y).symm g).f
  rw [element_symm,element_symm]
  rw [tensorHom_id,comp_whiskerRight,Category.assoc]

theorem element_product (f : X ⟶ A.X) (g : Y ⟶ A.X) :
    (element A _).symm ((f ⊗ₘ g) ≫ μ[A.X]) =
      (αₗ X Y (m)).hom ≫ X ⊴ₗ (element A Y).symm g ≫ (element A X).symm f := by
  apply Monad.Algebra.Hom.ext
  change _ = (α_ X Y A.X).hom ≫ (𝟙 X ⊗ₘ ((element A Y).symm g).f) ≫ ((element A X).symm f).f
  rw [element_symm,element_symm,element_symm]
  simpa only [tensorHom_def',whiskerLeft_id,id_whiskerRight,Category.id_comp,Category.assoc] using!
    Bimodule.triple (B := A) f g (𝟙 A.X)

theorem element_square (c : X ⊗ Y ≅ Y ⊗ X) (f : X ⊙ₗ m ⟶ m) (g : Y ⊙ₗ m ⟶ m) :
    ((αₗ X Y (m)).inv ≫ c.hom ⊵ₗ m ≫ (αₗ Y X (m)).hom) ≫ Y ⊴ₗ f ≫ g =
      X ⊴ₗ g ≫ f ↔
    c.hom ≫ (element A Y g ⊗ₘ element A X f) ≫ μ[A.X] =
      (element A X f ⊗ₘ element A Y g) ≫ μ[A.X] := by
  rw [← (element A (X ⊗ Y)).symm.injective.eq_iff,element_pre,element_product,element_product]
  simp only [Equiv.symm_apply_apply,Category.assoc,Iso.inv_comp_eq]

end CatLib.RightModules
