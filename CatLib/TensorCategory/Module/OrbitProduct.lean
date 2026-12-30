/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:54:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.ComponentEquivalence
public import CatLib.TensorCategory.Module.Gluing

/-! # Restriction and assembly of equivalences along action orbits

A module equivalence carries each indecomposable component to a single
component. Conversely, matching the components and choosing equivalences
between matched pairs suffices to construct a module equivalence if
the orbit set is finite. The comparison is by module natural isomorphisms
in both directions. Neither module category needs to be semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] [Linear k M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [MonoidalLeftAction C N] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (e : ActionOrbit k hM ≃ ActionOrbit k hN)

local notation "D" => (actionComponent.directSum k hM)
local notation "D'" => (IsInternalModuleDirectSum.reindex (actionComponent.directSum k hN) e)

/-- A choice of module equivalence for each matched pair of components. -/
abbrev ComponentFamily := (D).Equivalences D'

/-- The family obtained by restricting to all source components. -/
def restrictComponents (E : ModuleEquivalence C M N) (w : E.orbitEquiv k hM hN = e) :
    ComponentFamily k hM hN e :=
  fun i => E.componentEquivalence k hM hN (o := i) (p := e i) (Equiv.congr_fun w i)

variable [Finite (ActionOrbit k hM)] (A : ComponentFamily k hM hN e)

/-- Apply the matched equivalences componentwise and reassemble in the target. -/
def glueComponents : ModuleEquivalence C M N := (D).glue D' A

/-- Restricting an equivalence and then gluing recovers the original module functor. -/
def glue_restrictIso (E : ModuleEquivalence C M N) (w : E.orbitEquiv k hM hN = e) :
    (glueComponents k hM hN e (E.restrictComponents k hM hN e w)).toModuleFunctor ≅
      E.toModuleFunctor := by
  letI : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  exact ((D).glueComparisonEquiv D' _ E.toModuleFunctor).symm (fun i =>
    E.componentInclusion k hM hN (o := i) (p := e i) (Equiv.congr_fun w i))

/-- Gluing acts on action orbits by the given bijection. -/
@[simp] theorem orbitEquiv_glueComponents :
    (glueComponents k hM hN e A).orbitEquiv k hM hN = e := by
  let := fun i => fullSubcategoryAction _ ((D).stable i)
  let := fun i => fullSubcategoryAction _ ((D').stable i)
  ext o
  induction o using Quotient.inductionOn with
  | _ i =>
    let o := Quotient.mk (actionOrbitSetoid k hM) i
    let x : (actionComponent k hM o).FullSubcategory :=
      ⟨i.rep, (simpleSupportIn_rep_iff _ _).mpr rfl⟩
    let y := (A o).toFunctor.obj x
    let F := (glueComponents k hM hN e A).toFunctor
    let a : F.obj i.rep ≅ y.obj := (ModuleFunctor.forget.mapIso ((D).glueInclusion D' A o)).app x
    exact (simpleSupportIn_rep_iff _ _).mp
      ((actionComponent k hN (e o)).prop_of_iso ((SimpleClass.mapRepIso F i) ≪≫ a).symm y.property)

/-- Each restriction of the glued equivalence recovers the prescribed module functor. -/
def restrict_glueIso (i : ActionOrbit k hM) :
    letI := fullSubcategoryAction _ (actionComponent.stable k hM i)
    letI := fullSubcategoryAction _ (actionComponent.stable k hN (e i))
    ((glueComponents k hM hN e A).restrictComponents k hM hN e
      (orbitEquiv_glueComponents k hM hN e A) i).toModuleFunctor ≅ (A i).toModuleFunctor := by
  letI := fun j => fullSubcategoryAction _ ((D).stable j)
  letI := fun j => fullSubcategoryAction _ ((D').stable j)
  let E := glueComponents k hM hN e A
  let J := fullSubcategoryModuleInclusion _ ((D').stable i)
  letI : J.toFunctor.Faithful := inferInstanceAs (actionComponent k hN (e i)).ι.Faithful
  letI : J.toFunctor.Full := inferInstanceAs (actionComponent k hN (e i)).ι.Full
  have w : E.orbitEquiv k hM hN i = e i := Equiv.congr_fun (orbitEquiv_glueComponents k hM hN e A) i
  exact (ModuleFunctor.postcomposeFullyFaithful (M := (actionComponent k hM i).FullSubcategory) J).preimageIso
    (E.componentInclusion k hM hN w ≪≫ (D).glueInclusion D' A i)

/-- Equivalence can be tested component by component. This includes empty orbit sets. -/
theorem nonempty_iff_components :
    Nonempty (ModuleEquivalence C M N) ↔
      ∃ e : ActionOrbit k hM ≃ ActionOrbit k hN, Nonempty (ComponentFamily k hM hN e) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨_, ⟨E.restrictComponents k hM hN _ rfl⟩⟩
  · rintro ⟨e, ⟨A⟩⟩
    exact ⟨glueComponents k hM hN e A⟩

end CatLib.ModuleEquivalence
