/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:36:47 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence
public import CatLib.TensorCategory.Module.FiniteProduct
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.TensorCategory.Unitary.Pi
public import CatLib.TwoCategory.Modules.Pi

/-! # Unitary presentations and finite products

A presentation is a finite semisimple linear action with compatible
adjoints, together with a module equivalence to the given category. The
dagger is imposed only on the presenting category. This permits arbitrary
module equivalences as changes of presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction TwoCategory TensorCategory
open scoped CategoryTheory.PiAbelian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 170000

universe u v t w
variable (C : Type t) [Category.{v} C] [UFC C]

/-- A C*-model of a left module category over a unitary fusion category. -/
structure Presentation (M : Type*) [Category* M] [MonoidalLeftAction C M] where
  model : ModCat.{v,u} ℂ C
  [cstar : CStarCategory model]
  [daggerAction : DaggerAction C model]
  comparison : ModuleEquivalence C model M

namespace Presentation
attribute [instance] cstar daggerAction

variable {C} {M N : Type*} [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]

theorem unitary (P : Presentation.{u} C M) :
    letI := AdmitsFusion.ofExisting ℂ C
    letI := IsUnitaryFusion.ofExisting C
    IsUnitaryModuleCategory C P.model := by
  let := AdmitsFusion.ofExisting ℂ C
  let := IsUnitaryFusion.ofExisting C
  exact IsUnitaryModuleCategory.ofExisting C P.model P.model.semisimple

/-- A change of the target category leaves the dagger model unchanged. -/
def transport (P : Presentation.{u} C M) (e : ModuleEquivalence C M N) :
    Presentation.{u} C N where
  model := P.model
  comparison := P.comparison.trans e

/-- Any already unitary action is its own presentation. -/
def ofAction (D : ModCat.{v,u} ℂ C) [CStarCategory D] [DaggerAction C D] :
    Presentation.{u} C D where
  model := D
  comparison := ModuleEquivalence.refl C D

/-- A finite family of unitary presentations presents the dependent
product, including the empty product. -/
def pi {I : Type} [Finite I] {A : I → Type*} [∀ i, Category (A i)]
    [∀ i, MonoidalLeftAction C (A i)] (P : ∀ i, Presentation.{u} C (A i)) :
    Presentation.{u} C (∀ i, A i) where
  model := ModCat.pi (fun i => (P i).model)
  cstar := CStarCategory.pi (M := fun i => (P i).model)
  daggerAction := DaggerAction.pi (M := fun i => (P i).model)
  comparison := ModuleEquivalence.piCongr (fun i => (P i).comparison)

end Presentation
end CatLib.Unitary.Modules
