/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:56:04 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Basic
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Module equivalence after extension and restriction

The Deligne counit identifies the restricted action on a lifted module
with the original one. Its inverse is monoidal by transport. Evaluating
this monoidal isomorphism at `m` supplies the structure isomorphism of
the identity functor between the two module categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.InternalModule
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

section
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (t : F ⟶ G) [t.IsMonoidal]

/-- A monoidal transformation is compatible with the inverse tensorators. -/
theorem tensor_compat (X Y : C) :
    t.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (t.app X ⊗ₘ t.app Y) := by
  apply (cancel_epi (μ F X Y)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc, μ_δ, Category.comp_id, μ_δ_assoc]

/-- Compatibility with inverse unit constraints. -/
theorem unit_compat : t.app (𝟙_ C) ≫ η G = η F := by
  apply (cancel_epi (ε F)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.unit, ε_η, ε_η]

end

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier]
    (N : ModCat.{u,u+1} k A.carrier)

/-- Identity on objects and arrows, from the recovered action to the original one. -/
def comparison : (internalize N).external.carrier ⥤ N.carrier := 𝟭 N.carrier

/-- The monoidal comparison on endofunctors intertwines both module actions. -/
@[instance_reducible] def comparisonLax : (comparison N).LaxLeftLinear A.carrier := by
  letI := Functor.Monoidal.transport (comparisonIso N)
  let : (comparisonIso N).hom.IsMonoidal := natTransIsMonoidal_of_transport (comparisonIso N)
  exact {
    μₗ := fun a m => ((comparisonIso N).hom.app a).unmop.app m
    μₗ_naturality_left := fun f m => congrArg (fun t => t.unmop.app m)
      ((comparisonIso N).hom.naturality f)
    μₗ_naturality_right := fun a {_ _} f => ((comparisonIso N).hom.app a).unmop.naturality f
    μₗ_associativity := fun a b m => by
      have h := tensor_compat (comparisonIso N).hom a b
      rw [tensorHom_def'] at h
      exact congrArg (fun t => t.unmop.app m) h
    μₗ_unitality := fun m =>
      (congrArg (fun t => t.unmop.app m) (unit_compat (comparisonIso N).hom)).symm }

/-- Extension and restriction recover `N` up to a module equivalence whose
underlying functor is the identity. -/
def comparisonEquivalence :
    ModuleEquivalence A.carrier (internalize N).external.carrier N.carrier := by
  letI := comparisonLax N
  let (a : A) (m : (internalize N).external) :
      IsIso (Functor.LaxLeftLinear.μₗ (comparison N) a m) :=
    inferInstanceAs (IsIso ((((comparisonIso N).app a).unmop.app m).hom))
  exact { toFunctor := comparison N
          linear := ModuleInternalHom.leftLinearOfIsIso (C := A.carrier) _
          isEquivalence := inferInstanceAs (𝟭 N.carrier).IsEquivalence }

/-- The action 1-cell produced by the Deligne extension represents `N` in `ModCat`. -/
def externalInternalize : Bicategory.Equivalence (internalize N).external N :=
  ModCat.ofModuleEquivalence (comparisonEquivalence N)

end CatLib.TwoCategory.TwoVect.InternalModule
