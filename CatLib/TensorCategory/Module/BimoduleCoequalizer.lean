/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:33:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.TransportActions
public import Mathlib.CategoryTheory.Monad.Limits

/-! # The bimodule tensor product in the category of right modules

The usual balanced coequalizer also computes the relative tensor product
before forgetting the right action. Its quotient intertwines the outer
left action. These two properties let module functors transport the product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {R S A : Mon C} (L : Bimod R S) (N : Bimod S A)

/-- The quotient to the relative tensor product as a right module map. -/
def quotient : L.X ⊙ₗ right N ⟶ right (L.tensorBimod N) where
  f := coequalizer.π (L.actRight ▷ N.X) ((α_ L.X S.X N.X).hom ≫ L.X ◁ N.actLeft)
  h := by
    change _ = ((α_ L.X N.X A.X).hom ≫ L.X ◁ N.actRight) ≫ _
    rw [Category.assoc]
    exact Bimod.TensorBimod.π_tensor_id_actRight L N

abbrev first := L.actRight ⊵ₗ right N
abbrev second := (αₗ L.X S.X (right N)).hom ≫ L.X ⊴ₗ γ[S.X,right N]

theorem balance : first L N ≫ quotient L N = second L N ≫ quotient L N := by
  apply Monad.Algebra.Hom.ext
  change (L.actRight ⊗ₘ 𝟙 N.X) ≫ _ =
    ((α_ L.X S.X N.X).hom ≫ (𝟙 L.X ⊗ₘ N.actLeft)) ≫ _
  rw [tensorHom_id, id_tensorHom]
  exact coequalizer.condition _ _

/-- The relative tensor cofork is colimiting in the category of right modules. -/
def quotientIsColimit : IsColimit (Cofork.ofπ (quotient L N) (balance L N)) := by
  let U := (rightModuleMonad A.X).forget
  let : PreservesColimitsOfShape WalkingParallelPair ((rightModuleMonad A.X) : C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight A.X))
  apply isColimitOfIsColimitCoforkMap U (balance L N)
  have h₁ : U.map (first L N) = L.actRight ▷ N.X := tensorHom_id ..
  have h₂ : U.map (second L N) = (α_ L.X S.X N.X).hom ≫ L.X ◁ N.actLeft := by
    change (α_ L.X S.X N.X).hom ≫ (𝟙 L.X ⊗ₘ N.actLeft) = _
    rw [id_tensorHom]
  refine Cofork.isColimitOfIsos _ (coequalizerIsCoequalizer (L.actRight ▷ N.X)
    ((α_ L.X S.X N.X).hom ≫ L.X ◁ N.actLeft)) _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using h₁
  · simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using h₂
  · simp [U, quotient]
    exact Category.id_comp _

@[reassoc] theorem quotient_left :
    R.X ⊴ₗ quotient L N ≫ γ[R.X,right (L.tensorBimod N)] =
      (αₗ R.X L.X (right N)).inv ≫ L.actLeft ⊵ₗ right N ≫ quotient L N := by
  apply Monad.Algebra.Hom.ext
  change (𝟙 R.X ⊗ₘ (quotient L N).f) ≫ _ =
    (α_ _ _ _).inv ≫ (L.actLeft ⊗ₘ 𝟙 N.X) ≫ _
  rw [id_tensorHom, tensorHom_id]
  exact Bimod.TensorBimod.whiskerLeft_π_actLeft L N

instance epi_act_quotient (X : C) : Epi (X ⊴ₗ quotient L N) := by
  apply (rightModuleMonad A.X).forget.epi_of_epi_map
  change Epi (𝟙 X ⊗ₘ (quotient L N).f)
  rw [id_tensorHom]
  exact inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π _ _)))

end CatLib.Bimodule
