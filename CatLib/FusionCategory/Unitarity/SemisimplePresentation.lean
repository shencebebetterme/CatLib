/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:52:09 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModulePresentation
public import CatLib.FusionCategory.Unitarity.ModuleLifts
public import CatLib.FusionCategory.ModuleProduct

/-! # Unitary presentations of finite semisimple module categories

The orbit components admit presentations by connected normalized
Q-systems. Their product presents the entire category. Neither a choice
of generator nor nontriviality of the action is a hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules.Presentation
open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCategory TwoCategory
open scoped CategoryTheory.PiAbelian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 170000

universe v t w
variable (C : Type t) [Category.{v} C] [UFC C]

section
variable {M : Type w} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M ℂ] (ss : ∀ m : M, IsFiniteSemisimple m)

include ss in
theorem nonempty_of_indecomposable (nz : Nonempty (SimpleClass M))
    (irr : IsIndecomposableSemisimpleAction (C := C) (M:=M)) :
    Nonempty (Presentation.{max t v} C M) := by
  obtain ⟨B,q,_,E,_⟩ := (ModuleInternalHom.indecomposable_iff_dagger_presentation C M).mp
    ⟨nz,ss,irr⟩
  let := q.moduleAbelian
  let := q.finiteModule
  let := q.linearAction
  let := q.moduleCStar
  let D := ModCat.of ℂ C q.daggerModule.FullSubcategory q.semisimpleModule
  exact ⟨{model := D, cstar := q.moduleCStar, daggerAction := q.daggerAction,
          comparison := E.inverse}⟩

include ss in
/-- Every finite semisimple module category over a unitary fusion
category has a unitary presentation. Neither input universe depends
on the universes of the acting category. -/
theorem nonempty [FiniteAbelianCategory ℂ M] :
    Nonempty (Presentation.{max t v} C M) := by
  obtain ⟨n,D,cat,ab,lin,act,fin,lact,nz,ss',irr,⟨E⟩⟩ := ModuleEquivalence.exists_pi ℂ C ss
  let P i := Classical.choice (nonempty_of_indecomposable C (ss' i) (nz i) (irr i))
  exact ⟨(pi P).transport E.inverse⟩

end

variable {C} {M : Type w} [Category* M] [MonoidalLeftAction C M]
universe u u'

/-- Two presentations of the same module category are equivalent by a
dagger functor with unitary action constraints. The equivalence and
the comparison to the original category form a commuting triangle
up to an isomorphism of module functors. -/
theorem change (P : Presentation.{u} C M) (Q : Presentation.{u'} C M) :
    ∃ F : (unitaryFunctor C P.model Q.model).FullSubcategory,
      F.obj.toFunctor.IsEquivalence ∧
      Nonempty ((P.functors Q).functor.obj F ≅ (ModuleEquivalence.refl C M).toModuleFunctor) :=
  P.lift_equivalence Q (ModuleEquivalence.refl C M)

variable [Abelian M] [Linear ℂ M] [LinearModuleCategory C M ℂ]

theorem finiteSemisimple (P : Presentation.{u} C M) :
    FiniteAbelianCategory ℂ M ∧ ∀ m : M, IsFiniteSemisimple m := by
  let E := P.comparison.inverse
  let e := E.toFunctor.asEquivalence
  let : e.functor.Linear ℂ := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨FiniteAbelianCategory.ofLinearEquivalence ℂ e,
    isFiniteSemisimple_of_equivalence e P.model.semisimple⟩

variable (C)

/-- Existence and recognition of unitary presentations use precisely
the ordinary finiteness and semisimplicity conditions. -/
theorem nonempty_iff (M : Type*) [Category* M] [MonoidalLeftAction C M] [Abelian M]
    [Linear ℂ M] [LinearModuleCategory C M ℂ] :
    Nonempty (Presentation.{max t v} C M) ↔
    FiniteAbelianCategory ℂ M ∧ ∀ m : M, IsFiniteSemisimple m := by
  constructor
  · rintro ⟨P⟩
    exact P.finiteSemisimple
  · rintro ⟨h,ss⟩
    exact nonempty C ss

end CatLib.Unitary.Modules.Presentation
