/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:22:12 +08:00
-/
import CatLib.TensorCategory.Module.OrbitRestriction
import CatLib.TensorCategory.Module.OrbitTransformations
import CatLib.TensorCategory.Module.OrbitScalarNaturality
import CatLib.TwoCategory.Modules.OrbitNaturality

/-! Equivalence, restriction and gluing of the indecomposable summands. -/

noncomputable section
namespace ModuleOrbitNaturalityTests
open CategoryTheory MonoidalCategory CatLib CatLib.ModuleEquivalence
open scoped CatLib.SerreSubcategory

section Exact
variable (k : Type*) [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] [Linear k M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [MonoidalLeftAction C N] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (E F : ModuleEquivalence C M N) (e : ActionOrbit k hM ≃ ActionOrbit k hN)

example (a : E.toFunctor ≅ F.toFunctor) :
    E.orbitEquiv k hM hN = F.orbitEquiv k hM hN :=
  orbitEquiv_congr k hM hN a

example (a : E.toModuleFunctor ⟶ F.toModuleFunctor) (i : MatchingOrbits k hM hN E F)
    (x : (actionComponent k hM i.val).FullSubcategory) :
    letI := fun j => fullSubcategoryAction _ (actionComponent.stable k hM j)
    letI := fun j => fullSubcategoryAction _ (actionComponent.stable k hN j)
    ((E.matchingHomEquiv k hM hN F a i).hom.app x).hom = a.hom.app x.obj :=
  matchingHomEquiv_app k hM hN E F a i x

example (ne : ∀ i, E.orbitEquiv k hM hN i ≠ F.orbitEquiv k hM hN i)
    (a : E.toModuleFunctor ⟶ F.toModuleFunctor) : a = 0 :=
  (subsingleton_hom_of_disjoint k hM hN E F ne).elim a 0

example (G : ModuleEquivalence C M N)
    (ne : ∀ i, E.orbitEquiv k hM hN i = G.orbitEquiv k hM hN i →
      E.orbitEquiv k hM hN i ≠ F.orbitEquiv k hM hN i)
    (a : E.toModuleFunctor ⟶ F.toModuleFunctor)
    (b : F.toModuleFunctor ⟶ G.toModuleFunctor) : a ≫ b = 0 :=
  comp_eq_zero_of_no_common_orbit k hM hN E F G ne a b

example (x : M) (i : ActionOrbit k hM) (hx : actionComponent k hM i x) :
    actionComponent k hN (E.orbitEquiv k hM hN i) (E.toFunctor.obj x) :=
  (E.actionComponent_iff k hM hN i x).mpr hx

example (f : ActionOrbit k hM → k) (m : M) :
    E.toFunctor.map ((ModuleFunctor.orbitScalars k hM f).asHom.hom.app m) =
      (ModuleFunctor.orbitScalars k hN (f ∘ (E.orbitEquiv k hM hN).symm)).asHom.hom.app
        (E.toFunctor.obj m) :=
  E.orbitScalars_natural k hM hN f m

example :
    letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hM i)
    letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hN (e i))
    (restrictionFunctor k hM hN e).FullyFaithful :=
  restrictionFullyFaithful k hM hN e

example [Finite (ActionOrbit k hM)] :
    letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hM i)
    letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hN (e i))
    (restrictionFunctor k hM hN e).IsEquivalence := by
  let := fun i => fullSubcategoryAction _ (actionComponent.stable k hM i)
  let := fun i => fullSubcategoryAction _ (actionComponent.stable k hN (e i))
  infer_instance

example [Finite (ActionOrbit k hM)] (A : ComponentFamily k hM hN e) :
    letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hM i)
    letI := fun i => fullSubcategoryAction _ (actionComponent.stable k hN (e i))
    ((restrictionEquivalence k hM hN e).inverse.obj A).val = glueComponents k hM hN e A := rfl

example [Finite (ActionOrbit k hM)] (A : ComponentFamily k hM hN e) :
    (glueComponents k hM hN e A).orbitEquiv k hM hN = e := by simp

example [Finite (ActionOrbit k hM)] :
    (glueComponents k hM hN _ (E.restrictComponents k hM hN _ rfl)).toModuleFunctor ≅
      E.toModuleFunctor :=
  E.glue_restrictIso k hM hN _ rfl

example [IsEmpty (ActionOrbit k hM)] [IsEmpty (ActionOrbit k hN)] :
    Nonempty (ModuleEquivalence C M N) := by
  apply (nonempty_iff_components k hM hN).mpr
  exact ⟨Equiv.equivOfIsEmpty _ _, ⟨fun i => isEmptyElim i⟩⟩

end Exact

section Bundled
open CatLib.TwoCategory CatLib.TwoCategory.ModCat
universe u t
variable {k : Type u} [Field k] {C : Type t} [Category.{u} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [EnoughProjectives C]
    {M N : ModCat.{u,u+1} k C} (E : Bicategory.Equivalence M N)
    {I : Type} [Finite I] (e : I ≃ ActionOrbit k M.exactAction)

example : OrbitSum.split M e ≫ (OrbitSum.onFamily E e).hom ≅
    E.hom ≫ OrbitSum.split N (e.trans (componentMap E)) :=
  OrbitSum.splitSquare E e

example (i : ActionOrbit k M.exactAction) :
    OrbitSum.projection M i ≫ (ModCat.componentEquivalence E (i := i) rfl).hom ≅
      E.hom ≫ OrbitSum.projection N (componentMap E i) :=
  projectionSquare E rfl

open CategoryTheory.Bicategory
variable (F : Bicategory.Equivalence M N) (u : componentMap E = componentMap F)
    (a : E.hom ⟶ F.hom)

example : OrbitSum.split M e ◁ OrbitSum.onFamilyCell E e F u a ≫
      (OrbitSum.splitSquare F e).hom =
    (OrbitSum.splitSquareOver E e u).hom ≫
      a ▷ OrbitSum.split N (e.trans (componentMap F)) :=
  OrbitSum.splitSquare_naturality E e F u a

example (i : ActionOrbit k M.exactAction) :
    OrbitSum.projection M i ◁ componentCellEquiv E F u a i ≫
      (projectionSquare F (i := i) rfl).hom =
    (projectionSquare E (Equiv.congr_fun u i)).hom ≫
      a ▷ OrbitSum.projection N (componentMap F i) :=
  projectionSquare_naturality E F u a i

end Bundled

#print axioms CategoryTheory.Semisimple.IsRetractOfFiniteSum.extend
#print axioms CategoryTheory.Semisimple.IsRetractOfFiniteSum.extendIso
#print axioms IsInternalModuleDirectSum.natTransEquiv
#print axioms IsInternalModuleDirectSum.moduleIsoEquiv
#print axioms IsInternalModuleDirectSum.glueComparisonEquiv
#print axioms IsInternalModuleDirectSum.isEquivalence_of_restrictions
#print axioms IsInternalModuleDirectSum.restrictHomEquivOn
#print axioms ModuleEquivalence.matchingHomEquiv
#print axioms ModuleEquivalence.comp_eq_zero_of_no_common_orbit
#print axioms ModuleEquivalence.orbitEquiv
#print axioms ModuleEquivalence.componentEquivalence_trans
#print axioms ModuleEquivalence.restrictionFullyFaithful
#print axioms ModuleEquivalence.restrictionEquivalence
#print axioms ModuleEquivalence.restrictionEquivalence_counit
#print axioms ModuleEquivalence.restriction_isEquivalence
#print axioms ModuleEquivalence.iso_iff_components
#print axioms ModuleEquivalence.dual_summand
#print axioms CategoryTheory.Bicategory.mateEquiv_naturality
#print axioms IsInternalModuleDirectSum.assemblyIso_naturality
#print axioms CatLib.TwoCategory.ModCat.componentMap_of_compIso
#print axioms CatLib.TwoCategory.ModCat.componentMap_of_inverse
#print axioms CatLib.TwoCategory.ModCat.projectionSquare_naturality
#print axioms CatLib.TwoCategory.ModCat.OrbitSum.assembleSquare_naturality
#print axioms CatLib.TwoCategory.ModCat.OrbitSum.splitSquare_naturality
#print axioms CatLib.TwoCategory.ModCat.OrbitSum.splitSquare
#print axioms CatLib.TwoCategory.ModCat.inclusionSquare_naturality
#print axioms CatLib.TwoCategory.ModCat.iso_iff_components
end ModuleOrbitNaturalityTests
