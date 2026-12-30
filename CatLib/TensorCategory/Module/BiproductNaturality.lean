/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:37:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.Biproduct
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! # Naturality of summation in a module category

The mate lineator on summation is determined by the injections.
Consequently the usual comparison between the image of a biproduct
and the biproduct of the images is a module natural isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C I M N : Type*} [Category* C] [MonoidalCategory C]

/-- A family of module natural isomorphisms gives one on the product. -/
def piIso {S T : I → Type*} [∀ i, Category (S i)] [∀ i, Category (T i)]
    [∀ i, MonoidalLeftAction C (S i)] [∀ i, MonoidalLeftAction C (T i)]
    {F G : ∀ i, ModuleFunctor C (S i) (T i)} (a : ∀ i, F i ≅ G i) : pi F ≅ pi G :=
  isoMk (NatIso.pi (fun i => forget.mapIso (a i)))
    (fun X m => funext fun i => (a i).hom.comm X (m i))
    (fun X m => funext fun i => (a i).inv.comm X (m i))

/-- Evaluating the product at one index amounts to applying that one functor. -/
def evalPi {S T : I → Type*} [∀ i, Category (S i)] [∀ i, Category (T i)]
    [∀ i, MonoidalLeftAction C (S i)] [∀ i, MonoidalLeftAction C (T i)]
    (F : ∀ i, ModuleFunctor C (S i) (T i)) (i : I) :
    (eval C S i).comp (F i) ≅ (pi F).comp (eval C T i) := by
  let L := (eval C S i).comp (F i)
  let R := (pi F).comp (eval C T i)
  let e : L.toFunctor ≅ R.toFunctor := Iso.refl _
  have h : IsModuleNatTrans C e.hom := by
    intro X m
    change (μₗ (F i).toFunctor X (m i) ≫ (F i).toFunctor.map (𝟙 _)) ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 ((F i).toFunctor.obj (m i)) ≫ 𝟙 _ ≫ μₗ (F i).toFunctor X (m i)
    simp
  exact isoMk e h (IsModuleNatTrans.inv e h)

variable [LeftRigidCategory C] [Category* M] [HasZeroMorphisms M]
    [HasBiproductsOfShape I M] [MonoidalLeftAction C M]

/-- The unit of the summation-diagonal adjunction consists of the injections. -/
@[reassoc] theorem ι_biproduct_colineator (X : C) (m : I → M) (i : I) :
    biproduct.ι (fun j => X ⊙ₗ m j) i ≫ δₗ (biproduct C I M).toFunctor X m =
      X ⊴ₗ biproduct.ι m i := by
  let : (Functor.pi' fun _ : I => 𝟭 M).LeftLinear C :=
    (pi' (fun _ : I => id C M)).linear
  have h := congrFun (ModuleAdjunction.unit_colineator (C := C)
    (Pi.biproductAdjunction I M) X m) i
  change (biproduct.ι (fun j => X ⊙ₗ m j) i ≫ 𝟙 _) ≫
      δₗ (biproduct C I M).toFunctor X m = X ⊴ₗ (biproduct.ι m i ≫ 𝟙 _) ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

/-- A summand injection is a module transformation from evaluation to summation. -/
def biproductι (C M : Type*) [Category* C] [MonoidalCategory C] [LeftRigidCategory C]
    [Category* M] [HasZeroMorphisms M] [HasBiproductsOfShape I M] [MonoidalLeftAction C M]
    (i : I) : eval C (fun _ : I => M) i ⟶ biproduct C I M where
  hom := {
    app m := biproduct.ι m i
    naturality _ _ f := (biproduct.ι_map f i).symm }
  comm X m := by
    change 𝟙 _ ≫ biproduct.ι (fun j => X ⊙ₗ m j) i =
      X ⊴ₗ biproduct.ι m i ≫ μₗ (biproduct C I M).toFunctor X m
    erw [Category.id_comp, ← ι_biproduct_colineator, Category.assoc, δₗ_comp_μₗ, Category.comp_id]

variable [Category* N] [HasZeroMorphisms N] [HasBiproductsOfShape I N]
    [MonoidalLeftAction C N]

/-- The summation comparison is compatible with the lineators of a strong module functor. -/
def mapBiproduct (I : Type*) [HasBiproductsOfShape I M] [HasBiproductsOfShape I N]
    (F : ModuleFunctor C M N) [F.toFunctor.PreservesZeroMorphisms]
    [PreservesBiproductsOfShape I F.toFunctor] :
    (pi (fun _ : I => F)).comp (biproduct C I N) ≅ (biproduct C I M).comp F := by
  let L := (pi (fun _ : I => F)).comp (biproduct C I N)
  let R := (biproduct C I M).comp F
  let e : L.toFunctor ≅ R.toFunctor := NatIso.ofComponents
    (fun m => (F.toFunctor.mapBiproduct m).symm) (by
      intro m n f
      change biproduct.map (fun i => F.toFunctor.map (f i)) ≫ (F.toFunctor.mapBiproduct n).inv =
        (F.toFunctor.mapBiproduct m).inv ≫ F.toFunctor.map (biproduct.map f)
      apply biproduct.hom_ext'
      intro i
      simp only [Functor.mapBiproduct_inv, biproduct.ι_map_assoc, biproduct.ι_desc,
        biproduct.ι_desc_assoc, ← F.toFunctor.map_comp, biproduct.ι_map])
  have he : IsModuleNatTrans C e.hom := by
    intro X m
    let n : I → N := fun i => F.toFunctor.obj (m i)
    apply (cancel_epi (δₗ (biproduct C I N).toFunctor X n)).mp
    change δₗ (biproduct C I N).toFunctor X n ≫
        (μₗ (biproduct C I N).toFunctor X n ≫
          biproduct.map (fun i => μₗ F.toFunctor X (m i))) ≫
          (F.toFunctor.mapBiproduct (fun i => X ⊙ₗ m i)).inv =
      δₗ (biproduct C I N).toFunctor X n ≫ X ⊴ₗ (F.toFunctor.mapBiproduct m).inv ≫
        μₗ F.toFunctor X (⨁ m) ≫ F.toFunctor.map (μₗ (biproduct C I M).toFunctor X m)
    rw [Category.assoc, δₗ_comp_μₗ_assoc]
    apply biproduct.hom_ext'
    intro i
    erw [biproduct.ι_map_assoc, ι_biproduct_colineator_assoc X n i, ← actionHomRight_comp_assoc,
      Functor.mapBiproduct_inv, biproduct.ι_desc, Functor.mapBiproduct_inv, biproduct.ι_desc,
      μₗ_naturality_right_assoc, ← F.toFunctor.map_comp, ← ι_biproduct_colineator,
      Category.assoc, δₗ_comp_μₗ, Category.comp_id]
  exact isoMk e he (IsModuleNatTrans.inv e he)

end CatLib.ModuleFunctor
