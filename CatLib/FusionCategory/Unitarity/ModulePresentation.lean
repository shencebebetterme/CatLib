/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:22:19 +08:00
-/
module

public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.Unitarity.QSystemAction
public import CatLib.TensorCategory.Condensation.SchurNormalization
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.TwoCategory.ChangeAlgebra

/-! # Unitary presentations of indecomposable module categories

Present a nonzero indecomposable semisimple module category by the
internal end of a simple object. Normalize that algebra and compare
the two actions by restriction of scalars and the dagger inclusion.
No braiding, commutativity or multiplicity bound occurs in this construction.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
universe v w

variable {C : Type*} [Category.{v} C] [UFC C]

namespace QuantumSchur

/-- Restriction along the normalizing algebra isomorphism and passage to
dagger modules respect the action of the original category. -/
theorem module_presentation (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (d : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1) :
    ∃ (B : Mon C) (_ : A ≅ B) (q : IsNormalizedQSystem B.X),
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧
      ∃ E : ModuleEquivalence C (RightModules A.X) q.daggerModule.FullSubcategory,
        E.toFunctor.Linear ℂ := by
  obtain ⟨i,h⟩ := exists_normalized_of_connected A.X sep d
  let B : Mon C := { X := A.X, mon := MonObj.ofIso i }
  let e : A ≅ B := @Mon.mkIso' C _ _ A.X A.X A.mon (MonObj.ofIso i) i (isMonHom_ofIso i)
  have q : IsNormalizedQSystem B.X := h
  let E := (TwoCategory.rightModulesEquivalence e).trans q.moduleEquivalence.inverse
  let := q.moduleAbelian
  let := q.linearAction
  exact ⟨B,e,q,d,E,ModuleFunctor.linearOfAction ℂ E.toModuleFunctor⟩

end QuantumSchur

namespace ModuleInternalHom

variable (C) (M : Type w) [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]

/-- Every nonzero indecomposable semisimple module category over a
unitary fusion category is linearly module equivalent to the dagger
modules of a connected normalized Q-system. -/
theorem indecomposable_iff_dagger_presentation :
    (Nonempty (SimpleClass M) ∧ (∀ m : M, IsFiniteSemisimple m) ∧
      IsIndecomposableSemisimpleAction (C := C) (M := M)) ↔
    ∃ (B : Mon C) (q : IsNormalizedQSystem B.X),
      Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 ∧
      ∃ E : ModuleEquivalence C M q.daggerModule.FullSubcategory, E.toFunctor.Linear ℂ := by
  rw [indecomposable_iff_connected_presentation ℂ]
  constructor
  · rintro ⟨A,sep,d,E,_⟩
    obtain ⟨B,_,q,n,F,_⟩ := QuantumSchur.module_presentation A sep d
    let := q.moduleAbelian
    let := q.linearAction
    exact ⟨B,q,n,E.trans F,ModuleFunctor.linearOfAction ℂ (E.trans F).toModuleFunctor⟩
  · rintro ⟨B,q,n,E,_⟩
    let T := E.trans q.moduleEquivalence
    exact ⟨B,q.separable,n,T,ModuleFunctor.linearOfAction ℂ T.toModuleFunctor⟩

end ModuleInternalHom
end CatLib
