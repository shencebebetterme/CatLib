/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:52:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.Gluing

/-! # Naturality of the assembly comparison

An equivariant transformation between two equivalences can be checked on
the component inclusions. The assembly comparisons then intertwine the
product transformation with the ambient one. Neither transformation is
required to be invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Products of module functors and transformations, taken coordinatewise. -/
def ModuleFunctor.piFunctor {I : Type*} (C : Type*) [Category* C] [MonoidalCategory C]
    (S T : I → Type*) [∀ i, Category (S i)] [∀ i, Category (T i)]
    [∀ i, MonoidalLeftAction C (S i)] [∀ i, MonoidalLeftAction C (T i)] :
    (∀ i, ModuleFunctor C (S i) (T i)) ⥤ ModuleFunctor C (∀ i, S i) (∀ i, T i) where
  obj := ModuleFunctor.pi
  map a := {
    hom := NatTrans.pi (fun i => (a i).hom)
    comm X m := funext fun i => (a i).comm X (m i) }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace IsInternalModuleDirectSum
open ModuleFunctor

variable {C M N I : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [MonoidalLeftAction C N]
    {S : I → ObjectProperty M} {T : I → ObjectProperty N}
    (d : IsInternalModuleDirectSum C S) (e : IsInternalModuleDirectSum C T)
    [Finite I] [LeftRigidCategory C]

local notation "src" => (fun i => ObjectProperty.FullSubcategory (S i))
local notation "tgt" => (fun i => ObjectProperty.FullSubcategory (T i))

/-- The comparison on a summand is the chosen local comparison followed
by the image of the summand injection. -/
theorem ι_assemblyIso (A : d.Equivalences e) (E : ModuleEquivalence C M N)
    (a : d.Comparisons e A E.toModuleFunctor) (X : ∀ i, src i) (i : I) :
    letI := fun j => fullSubcategoryAction _ (d.stable j)
    letI := fun j => fullSubcategoryAction _ (e.stable j)
    biproduct.ι (fun j => ((A j).toFunctor.obj (X j)).obj) i ≫
        (d.assemblyIso e A E a).hom.hom.app X =
      (a i).hom.hom.app (X i) ≫ E.toFunctor.map (biproduct.ι (fun j => (X j).obj) i) := by
  let := fun j => fullSubcategoryAction _ (d.stable j)
  let := fun j => fullSubcategoryAction _ (e.stable j)
  let : E.toFunctor.PreservesZeroMorphisms := by
    let : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
    infer_instance
  let : PreservesBiproductsOfShape I E.toFunctor :=
    preservesBiproductsOfShape_of_preservesProductsOfShape E.toFunctor
  change biproduct.ι (fun j => ((A j).toFunctor.obj (X j)).obj) i ≫
      (𝟙 _ ≫ biproduct.map (fun j => (a j).hom.hom.app (X j)) ≫ 𝟙 _ ≫
        (E.toFunctor.mapBiproduct (fun j => (X j).obj)).inv ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id, Functor.mapBiproduct_inv,
    biproduct.ι_map_assoc, biproduct.ι_desc]

/-- A commuting square on every summand gives a commuting square after
assembly, even for noninvertible transformations. -/
theorem assemblyIso_naturality (A B : d.Equivalences e) (E F : ModuleEquivalence C M N)
    (a : d.Comparisons e A E.toModuleFunctor) (b : d.Comparisons e B F.toModuleFunctor)
    (f : E.toModuleFunctor ⟶ F.toModuleFunctor)
    (g : letI := fun i => fullSubcategoryAction _ (d.stable i)
         letI := fun i => fullSubcategoryAction _ (e.stable i)
         ∀ i, (A i).toModuleFunctor ⟶ (B i).toModuleFunctor)
    (comm : letI := fun i => fullSubcategoryAction _ (d.stable i)
            letI := fun i => fullSubcategoryAction _ (e.stable i)
            ∀ i (m : src i), ((g i).hom.app m).hom ≫ (b i).hom.hom.app m =
              (a i).hom.hom.app m ≫ f.hom.app m.obj) :
    letI := fun i => fullSubcategoryAction _ (d.stable i)
    letI := fun i => fullSubcategoryAction _ (e.stable i)
    ModuleFunctor.whiskerRight ((piFunctor C src tgt).map g) e.equivalence.toModuleFunctor ≫
        (d.assemblyIso e B F b).hom =
      (d.assemblyIso e A E a).hom ≫ ModuleFunctor.whiskerLeft d.equivalence.toModuleFunctor f := by
  let := fun i => fullSubcategoryAction _ (d.stable i)
  let := fun i => fullSubcategoryAction _ (e.stable i)
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext X
  change biproduct.map (fun j => ((g j).hom.app (X j)).hom) ≫
      (d.assemblyIso e B F b).hom.hom.app X =
    (d.assemblyIso e A E a).hom.hom.app X ≫ f.hom.app (⨁ fun j => (X j).obj)
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_map_assoc, d.ι_assemblyIso, ← Category.assoc, comm, Category.assoc,
    ← Category.assoc (biproduct.ι _ i), d.ι_assemblyIso, Category.assoc, f.hom.naturality]
  rfl

end IsInternalModuleDirectSum
end CatLib
