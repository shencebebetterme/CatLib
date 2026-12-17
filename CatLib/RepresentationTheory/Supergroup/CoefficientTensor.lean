/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:14:29 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.Scalars
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Base change of tensor products over commutative algebras

To change coefficients of a tensor product of two matrices, first
treat a tensor product with an identity matrix. In this case the
free tensorator inserts the algebra unit on the left. Symmetry and
composition give the product of two arbitrary matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup
open CategoryTheory MonoidalCategory Limits RightModules BraidedCategory
open Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {A B : CommMon C} {X Y Z W : C}

private theorem cotensorator (A : CommMon C) (X Y : C) :
    (δ (free A) X Y).hom = (freeTensoratorIso A.X X Y).hom := by
  let T := rightModuleMonad A.X
  change T.free.map (𝟙 _) ≫ δ T.free X Y = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  apply (T.adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  change (T).η.app _ ≫ _ = _
  erw [unit_freeCotensorator]
  change (((ρ_ X).inv ≫ X ◁ MonObj.one (X := A.X)) ⊗ₘ
      ((ρ_ Y).inv ≫ Y ◁ MonObj.one (X := A.X))) ≫ _ =
    ((ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ MonObj.one (X := A.X)) ≫
      (α_ X Y A.X).hom ≫ (freeTensorIso A.X X (T.free.obj Y)).hom.f
  rw [freeTensorIso_hom]
  change _ = _ ≫ _ ≫ ((ρ_ X).inv ≫ X ◁ MonObj.one (X := A.X)) ▷ (Y ⊗ A.X) ≫ _
  simp only [Category.assoc, MonoidalCategory.tensorHom_def']
  monoidal

local notation "T" => rightModuleMonad A.X

/-- The tensor product of matrices between free modules. -/
def product (f : (free A).obj X ⟶ (free A).obj Y) (g : (free A).obj Z ⟶ (free A).obj W) :
    (free A).obj (X ⊗ Z) ⟶ (free A).obj (Y ⊗ W) :=
  δ (free A) X Z ≫ (f ⊗ₘ g) ≫ μ (free A) Y W

private theorem quotient_natural {M M' N N' : RightModules A.X} (f : M ⟶ M') (g : N ⟶ N') :
    tensorQuotient M N ≫ (f ⊗ₘ g).f = (f.f ⊗ₘ g.f) ≫ tensorQuotient M' N' := by
  rw [← forget_tensorator, ← forget_tensorator]
  exact (μ_natural (T).forget f g).symm

theorem coeff_product_id (X : C) (g : (free A).obj Z ⟶ (free A).obj W) :
    coeff A _ _ (product (𝟙 ((free A).obj X)) g) =
      X ◁ coeff A Z W g ≫ (α_ X W A.X).inv := by
  have h := δ_μ (free A) X W
  have v : (δ (free A) X W).hom.f ≫ (μ (free A) X W).hom.f = 𝟙 ((T).obj (X ⊗ W)) :=
    congrArg (fun f => f.hom.f) h
  rw [cotensorator] at v
  change ((α_ X W A.X).hom ≫ (freeTensorIso A.X X ((T).free.obj W)).hom.f) ≫ _ = _ at v
  rw [Category.assoc, freeTensorIso_hom] at v
  have w := (Iso.eq_inv_comp (α_ X W A.X)).mpr v
  erw [Category.comp_id, Category.assoc] at w
  rw [coeff_apply, coeff_apply, product]
  have t : (δ (free A) X Z).hom = δ (T).free X Z := by
    change (T).free.map (𝟙 (X ⊗ Z)) ≫ δ (T).free X Z = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  change (T).η.app (X ⊗ Z) ≫ (δ (free A) X Z).hom.f ≫
    (𝟙 ((T).free.obj X) ⊗ₘ g.hom).f ≫ (μ (free A) X W).hom.f = _
  erw [t, unit_freeCotensorator_assoc]
  erw [reassoc_of% quotient_natural (A := A) (𝟙 ((T).free.obj X)) g.hom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, MonoidalCategory.tensorHom_def',
    Category.assoc, w]

@[reassoc] theorem μ_product (f : (free A).obj X ⟶ (free A).obj Y)
    (g : (free A).obj Z ⟶ (free A).obj W) :
    μ (free A) X Z ≫ product f g = (f ⊗ₘ g) ≫ μ (free A) Y W := by
  rw [product, μ_δ_assoc]

@[reassoc] theorem product_braiding (f : (free A).obj X ⟶ (free A).obj Y)
    (g : (free A).obj Z ⟶ (free A).obj W) :
    product f g ≫ (free A).map (β_ Y W).hom = (free A).map (β_ X Z).hom ≫ product g f := by
  apply (cancel_epi (μ (free A) X Z)).mp
  rw [μ_product_assoc, Functor.LaxBraided.braided, Functor.LaxBraided.braided_assoc,
    μ_product, braiding_naturality_assoc]

theorem change_product_id (u : A ⟶ B) (X : C) (g : (free A).obj Z ⟶ (free A).obj W) :
    change u (product (𝟙 ((free A).obj X)) g) =
      product (𝟙 ((free B).obj X)) (change u g) := by
  apply (coeff B _ _).injective
  rw [coeff_change, coeff_product_id, coeff_product_id, coeff_change, whiskerLeft_comp,
    Category.assoc, Category.assoc]
  exact congrArg (X ◁ coeff A Z W g ≫ ·) (associator_inv_naturality_right X W u.hom.hom).symm

theorem change_id_product (u : A ⟶ B) (Z : C) (f : (free A).obj X ⟶ (free A).obj Y) :
    change u (product f (𝟙 ((free A).obj Z))) =
      product (change u f) (𝟙 ((free B).obj Z)) := by
  apply (cancel_mono ((free B).map (β_ Y Z).hom)).mp
  rw [product_braiding, ← change_map u (β_ Y Z).hom, ← change_comp, product_braiding,
    change_comp, change_map, change_product_id]

theorem change_product (u : A ⟶ B) (f : (free A).obj X ⟶ (free A).obj Y)
    (g : (free A).obj Z ⟶ (free A).obj W) :
    change u (product f g) = product (change u f) (change u g) := by
  have eq {R : CommMon C} (a : (free R).obj X ⟶ (free R).obj Y)
      (b : (free R).obj Z ⟶ (free R).obj W) :
      product a b = product a (𝟙 ((free R).obj Z)) ≫ product (𝟙 ((free R).obj Y)) b := by
    rw [product, product, product, Category.assoc, Category.assoc, μ_δ_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  rw [eq, change_comp, change_id_product, change_product_id, ← eq]

end CatLib.Supergroup
