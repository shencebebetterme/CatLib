/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:41:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.TensorCategory.Module.RestrictStable
public import CatLib.TensorCategory.Module.SummandComparison
public import CatLib.TensorCategory.Module.SummandTransformations
public import Mathlib.CategoryTheory.HomCongr

/-! # Gluing module equivalences along orthogonal decompositions

For two internal direct sums with the same finite index set, equivalences
of the individual factors glue to an equivalence of the ambient categories.
The glued equivalence recovers the prescribed functor on each factor, up
to a module natural isomorphism. A functor admitting the prescribed
factor comparisons is itself an equivalence provided that it is additive.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsInternalModuleDirectSum
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleFunctor
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C M N I : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [MonoidalLeftAction C N]
    {S : I → ObjectProperty M} {T : I → ObjectProperty N}
    (d : IsInternalModuleDirectSum C S) (e : IsInternalModuleDirectSum C T)
local notation "src" => (fun i => ObjectProperty.FullSubcategory (S i))
local notation "tgt" => (fun i => ObjectProperty.FullSubcategory (T i))
local notation "inc" => (fun i => fullSubcategoryModuleInclusion _ (d.stable i))
local notation "inc'" => (fun i => fullSubcategoryModuleInclusion _ (e.stable i))

/-- A family of module equivalences, with the actions inherited from the ambient categories. -/
abbrev Equivalences :=
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (e.stable i)
  ∀ i, ModuleEquivalence C (src i) (tgt i)

variable [Finite I] [LeftRigidCategory C] (A : d.Equivalences e)

/-- Split, apply the equivalences one at a time, then sum the results. -/
def glue : ModuleEquivalence C M N := by
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (e.stable i)
  exact d.equivalence.inverse.trans ((ModuleEquivalence.piCongr A).trans e.equivalence)

/-- Gluing respects pointwise natural isomorphisms. -/
def glueIso {A B : d.Equivalences e}
    (a : letI := fun i => fullSubcategoryAction _ (d.stable i)
         letI := fun i => fullSubcategoryAction _ (e.stable i)
         ∀ i, (A i).toModuleFunctor ≅ (B i).toModuleFunctor) :
    (d.glue e A).toModuleFunctor ≅ (d.glue e B).toModuleFunctor := by
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (e.stable i)
  exact (precompose d.equivalence.inverse.toModuleFunctor N).mapIso
    ((postcompose e.equivalence.toModuleFunctor _).mapIso (piIso a))

/-- On any single summand the glued module functor agrees with the given one. -/
def glueInclusion (i : I) :
    letI := fun j => fullSubcategoryAction _ (d.stable j)
    letI := fun j => fullSubcategoryAction _ (e.stable j)
    (inc i).comp (d.glue e A).toModuleFunctor ≅ (A i).toModuleFunctor.comp (inc' i) := by
  letI := fun j => fullSubcategoryAction _ (d.stable j)
  letI := fun j => fullSubcategoryAction _ (e.stable j)
  let F := fun j => (A j).toModuleFunctor
  let K := (inc i).comp d.equivalence.inverse.toModuleFunctor
  let L := K.comp (pi F)
  have h (x : src i) (j : I) (ne : i ≠ j) : IsZero ((L.toFunctor.obj x) j).obj := by
    let y := (K.toFunctor.obj x) j
    have z : IsZero y := IsZero.of_full_of_faithful_of_isZero (S j).ι y (d.split_other ne x.property)
    exact (T j).ι.map_isZero ((A j).toFunctor.map_isZero z)
  let a : L.comp (eval C tgt i) ≅ F i :=
    compAssoc K (pi F) (eval C tgt i) ≪≫
      (precompose K _).mapIso (evalPi F i).symm ≪≫
      (compAssoc K (eval C src i) (F i)).symm ≪≫
      (postcompose (F i) _).mapIso (d.split_same i) ≪≫ idComp (F i)
  exact (compAssoc (inc i) d.equivalence.inverse.toModuleFunctor
      ((pi F).comp e.equivalence.toModuleFunctor)).symm ≪≫
    (compAssoc K (pi F) e.equivalence.toModuleFunctor).symm ≪≫
      (e.summandIso i L h).symm ≪≫ (postcompose (inc' i) _).mapIso a

/-- Comparisons of an ambient functor with each prescribed summand equivalence. -/
abbrev Comparisons (F : ModuleFunctor C M N) :=
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (e.stable i)
  ∀ i, (A i).toModuleFunctor.comp (inc' i) ≅ (inc i).comp F

/-- Summing the component comparisons gives an equivariant square of assembly functors. -/
def assemblyIso (E : ModuleEquivalence C M N) (a : d.Comparisons e A E.toModuleFunctor) :
    letI := fun i => fullSubcategoryAction _ (d.stable i)
    letI := fun i => fullSubcategoryAction _ (e.stable i)
    (ModuleEquivalence.piCongr A).toModuleFunctor.comp e.equivalence.toModuleFunctor ≅
      d.equivalence.toModuleFunctor.comp E.toModuleFunctor := by
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (e.stable i)
  let F := fun i => (A i).toModuleFunctor
  let H := fun _ : I => E.toModuleFunctor
  letI : PreservesBiproductsOfShape I E.toFunctor :=
    preservesBiproductsOfShape_of_preservesProductsOfShape E.toFunctor
  let b : (pi F).comp (pi inc') ≅ (pi inc).comp (pi H) :=
    piIso (F := fun i => (F i).comp (inc' i)) (G := fun i => (inc i).comp E.toModuleFunctor) a
  exact (compAssoc (pi F) (pi inc') (biproduct C I N)).symm ≪≫
    (postcompose (biproduct C I N) _).mapIso b ≪≫
    compAssoc (pi inc) (pi H) (biproduct C I N) ≪≫
    (precompose (pi inc) _).mapIso (mapBiproduct I E.toModuleFunctor) ≪≫
    (compAssoc (pi inc) (biproduct C I M) E.toModuleFunctor).symm

/-- Isomorphisms out of the glued functor correspond bijectively to compatible
comparisons on the summands. The other functor need only be additive. -/
def glueComparisonEquiv (F : ModuleFunctor C M N) [F.toFunctor.Additive] :
    ((d.glue e A).toModuleFunctor ≅ F) ≃ d.Comparisons e A F := by
  letI := fun i => fullSubcategoryAction _ (d.stable i)
  letI := fun i => fullSubcategoryAction _ (e.stable i)
  letI (X : C) : (actionLeft N X).Additive := by
    let := (actionDualAdjunction N (ᘁX) X).isLeftAdjoint
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (actionLeft N X)
    exact Functor.additive_of_preservesBinaryBiproducts _
  letI : (d.glue e A).toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  exact (d.moduleIsoEquiv (d.glue e A).toModuleFunctor F).trans
    (Equiv.piCongrRight fun i => Iso.isoCongr (d.glueInclusion e A i) (Iso.refl _))

/-- A functor sending matched summands to one another is an equivalence if its
restrictions are equivalences. Reflection of the support conditions is unnecessary. -/
theorem isEquivalence_of_restrictions (F : ModuleFunctor C M N) [F.toFunctor.Additive]
    (h : ∀ i (m : (S i).FullSubcategory), T i (F.toFunctor.obj m.obj))
    (a : letI := fun i => fullSubcategoryAction _ (d.stable i)
         letI := fun i => fullSubcategoryAction _ (e.stable i)
         ∀ i, (restrict (d.stable i) (e.stable i) F (h i)).toFunctor.IsEquivalence) :
    F.toFunctor.IsEquivalence := by
  let := fun i => fullSubcategoryAction _ (d.stable i)
  let := fun i => fullSubcategoryAction _ (e.stable i)
  let A : d.Equivalences e := fun i =>
    { toModuleFunctor := restrict (d.stable i) (e.stable i) F (h i), isEquivalence := a i }
  let b : d.Comparisons e A F := fun i =>
    restrictInclusion (d.stable i) (e.stable i) (F := F) (h i)
  let c := (d.glueComparisonEquiv e A F).symm b
  let iso : (d.glue e A).toFunctor ≅ F.toFunctor := ModuleFunctor.forget.mapIso c
  exact Functor.isEquivalence_of_iso iso

end CatLib.IsInternalModuleDirectSum
