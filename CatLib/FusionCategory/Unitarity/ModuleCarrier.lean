/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:13:38 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.FullyFaithful
public import CatLib.CategoryTheory.Dagger.Polar.Equivalence
public import CatLib.FusionCategory.Unitarity.SemisimplePresentation
public import CatLib.TensorCategory.Unitary.ActionAlong

/-! # Unitary presentations on the original carrier

A finite semisimple module category can retain its original linear
category when it is presented by a unitary action. The action is allowed
to change by a module equivalence. This keeps its object universe
independent of the universe of the acting unitary fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules.Presentation
open CategoryTheory MonoidalCategory TwoCategory
universe v u w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
/-- Lift an ordinary linear equivalence into a unitary module category by
giving its source compatible adjoints and a transported action. -/
theorem pullback (C : Type*) [Category* C] [MonoidalCategory C] [DaggerCategory C]
    [Abelian C] [Linear ℂ C] {M N : Type*} [Category* M] [Category* N]
    [Abelian M] [Linear ℂ M] [LocallyFinite ℂ M] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ] [CStarCategory N] [DaggerAction C N]
    (F : M ⥤ N) [F.IsEquivalence] [F.Linear ℂ] :
    ∃ (_ : CStarCategory M) (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M ℂ)
      (_ : DaggerAction C M) (E : ModuleEquivalence C M N),
      E.toFunctor = F ∧ unitaryFunctor C M N E.toModuleFunctor := by
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let ff := Functor.FullyFaithful.ofFullyFaithful F
  let := CStarCategory.ofFullyFaithful ff
  have h : PreservesDagger F := fun _ => ff.map_preimage _
  obtain ⟨G,i,j,_,_,uj,tri⟩ := CStarCategory.dagger_equivalence F h
  let e : M ≌ N := ⟨F,G,i,j,tri⟩
  let : e.functor.Linear ℂ := inferInstanceAs (F.Linear ℂ)
  let := LinearAction.along C e
  let := LinearAction.linearAlong C e ℂ
  let := DaggerAction.along C e h uj
  let E : ModuleEquivalence C M N :=
    { toFunctor := e.functor, linear := LinearAction.alongLinear C e }
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,E,rfl,h,?_⟩
  intro X m
  let := LinearAction.alongLinear C e
  change IsUnitaryIso (Functor.LeftLinear.μₗIso e.functor X m)
  rw [LinearAction.along_lineator]
  exact (uj _).symm

variable {C : Type t} [Category.{v} C] [UFC C]
  {M : Type u} [Category.{v} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
  (ss : ∀ m : M, IsFiniteSemisimple m)

include ss in
/-- A unitary action can be realized on any linearly equivalent finite
semisimple category of the same hom universe. -/
theorem ofLinearEquivalence {N : Type*} [Category* N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ] [CStarCategory N] [DaggerAction C N]
    (F : M ⥤ N) [F.IsEquivalence] [F.Linear ℂ] :
    ∃ Q : Presentation.{u} C N, Q.model.carrier = M := by
  obtain ⟨cs,act,lin,da,J,_⟩ := pullback C F
  exact ⟨{ model := ModCat.of ℂ C M ss
           cstar := cs
           daggerAction := da
           comparison := J },rfl⟩

variable [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]

include ss in
/-- Move a presentation to the original carrier. Its underlying linear
category is unchanged and the new action is equivalent to the given one. -/
theorem onCarrier (P : Presentation.{w} C M) :
    ∃ Q : Presentation.{u} C M, Q.model.carrier = M := by
  let E := P.comparison.inverse
  let : E.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  obtain ⟨Q,h⟩ := ofLinearEquivalence (C := C) ss E.toFunctor
  exact ⟨Q.transport P.comparison,h⟩

variable (C)
include ss in
/-- Both object universes are arbitrary. Only the hom universe is shared. -/
theorem exists_same_carrier : ∃ P : Presentation.{u} C M, P.model.carrier = M :=
  onCarrier ss (Classical.choice (nonempty C ss))

end CatLib.Unitary.Modules.Presentation
