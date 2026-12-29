/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:32:27 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardProduct
public import CatLib.TensorCategory.Center.SectionMultiplication
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.TensorCategory.Module.RestrictAction

/-! # Positive right linearity of module functors

A left module functor acquires the positive right lineator from the original
left lineator. The interchange follows from the crossing of module functors
with central translations.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open DualModuleCategory PositiveAction SectionTransport
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance]
  monoidalOppositeLeftAction actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M N : PicardModule k C)
local notation "I" => positiveInduction k C M.carrier

theorem positive_assoc_inv (X Y : Cᴹᵒᵖ) (m : M.morita.carrier) :
    let E := mopEquiv C
    letI : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
    letI := E.inverseMonoidal
    (αₗ X Y m).inv =
      (αₗ X.unmop Y.unmop m).inv ≫ μ E.inverse X Y ⊵ₗ m := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  change 𝟙 _ ≫ 𝟙 _ ≫ ev M (μ (I) X.unmop Y.unmop) m ≫ μ E.inverse X Y ⊵ₗ m = _
  rw [Category.id_comp, Category.id_comp, ev_positive]

theorem positive_unit_inv (m : M.morita.carrier) :
    let E := mopEquiv C
    letI : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
    letI := E.inverseMonoidal
    (λₗ[Cᴹᵒᵖ] m).inv = (λₗ[C] m).inv ≫ ε E.inverse ⊵ₗ m := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  change 𝟙 _ ≫ 𝟙 _ ≫ ((𝟙 _ ≫ (λₗ[C] m).inv) ≫ (𝟙 (𝟙_ C)) ⊵ₗ m) ≫ ε E.inverse ⊵ₗ m = _
  simp
  rfl

variable (T : ModuleFunctor C M.morita.carrier N.morita.carrier)
local notation "F" => T.toFunctor

/-- Under positive induction the same lineator works for the tensor-reversed action. -/
@[instance_reducible] def positiveRightLinear :
    (F).LeftLinear Cᴹᵒᵖ := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  let : (F).LaxLeftLinear Cᴹᵒᵖ := {
    μₗ X m := μₗ (F) X.unmop m
    μₗ_naturality_left {_ _} f m := μₗ_naturality_left (F) f.unmop m
    μₗ_naturality_right X {_ _} f := μₗ_naturality_right (F) X.unmop f
    μₗ_associativity X Y m := by
      apply (cancel_epi (αₗ X Y ((F).obj m)).inv).mp
      apply (cancel_mono ((F).map (αₗ X Y m).inv)).mp
      rw [Iso.inv_hom_id_assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
      rw [M.positive_assoc_inv X Y m, N.positive_assoc_inv X Y ((F).obj m), Functor.map_comp,
        Category.assoc]
      let f : X.unmop ⊗ Y.unmop ⟶ (X ⊗ Y).unmop := μ E.inverse X Y
      have h := congrArg (fun t => (αₗ X.unmop Y.unmop ((F).obj m)).inv ≫ t)
        (μₗ_naturality_left (F) f m)
      exact h.trans (by
        rw [← Category.assoc, ← μₗ_associativity_inv (F) X.unmop Y.unmop m,
          Category.assoc, Category.assoc]
        rfl)
    μₗ_unitality m := by
      apply (cancel_epi (λₗ[Cᴹᵒᵖ] ((F).obj m)).inv).mp
      apply (cancel_mono ((F).map (λₗ[Cᴹᵒᵖ] m).inv)).mp
      rw [Iso.inv_hom_id, Category.id_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [M.positive_unit_inv m, N.positive_unit_inv ((F).obj m), Functor.map_comp, Category.assoc]
      have h := congrArg (fun t => (λₗ[C] ((F).obj m)).inv ≫ t)
        (μₗ_naturality_left (F) (ε E.inverse) m)
      exact (h.trans (by
        rw [← Category.assoc, μₗ_unitality_inv (F) (C := C)])).symm }
  let (X : Cᴹᵒᵖ) (m : M.morita.carrier) : IsIso (μₗ (F) X m) :=
    inferInstanceAs (IsIso (μₗ (F) X.unmop m))
  exact ModuleInternalHom.leftLinearOfIsIso (F)

/-- A left module functor as a bimodule functor for the positive actions. -/
def bimoduleFunctor : BimoduleFunctor C C M.morita.carrier N.morita.carrier where
  toModuleFunctor := T
  rightLinear := M.positiveRightLinear N T
  interchange X m Y := by
    have h := (ModuleFunctor.centralTranslationCrossing ((Center.ofBraided C).obj Y) T).hom.comm X m
    exact (Category.assoc _ _ _).symm.trans h

/-- Each module transformation also respects the positive right lineators. -/
def positiveLift : ModuleFunctor C M.carrier N.carrier ⥤
    BimoduleFunctor C C M.morita.carrier N.morita.carrier where
  obj := M.bimoduleFunctor N
  map a := ⟨a.hom, a.comm, fun X m => a.comm X.unmop m⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the right square recovers the original transformation. -/
def positiveLiftFullyFaithful : (M.positiveLift N).FullyFaithful where
  preimage a := a.asLeft
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Positive induction upgrades a module equivalence, preserving the given functor. -/
def bimoduleEquivalence (e : ModuleEquivalence C M.carrier N.carrier) :
    BimoduleCategoryEquivalence C C M.morita.carrier N.morita.carrier := by
  let J := (M.positiveLift N).obj e.toModuleFunctor
  let : J.toFunctor.IsEquivalence := e.isEquivalence
  exact J.asEquivalence

@[simp] theorem bimoduleEquivalence_left (e : ModuleEquivalence C M.carrier N.carrier) :
    (M.bimoduleEquivalence N e).functor.toModuleFunctor = e.toModuleFunctor := rfl

end CatLib.PicardModule
