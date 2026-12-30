/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:04:05 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.ModuleIteration
public import CatLib.FusionCategory.Unitarity.Normalization
public import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence.Theorems
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Unitarity of module equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
section Normalization
variable {C M N : Type*} [Category.{v} C] [Category.{v} M] [Category.{v} N]
  [UnitaryFusionCategory C]
  [Abelian M] [Linear ℂ M]
  [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
variable [CStarCategory M] [CStarCategory N] [DaggerAction C M] [DaggerAction C N]
  {F : M ⥤ N}

open DaggerAction

variable (h : PreservesDagger F)
include h

omit [DaggerAction C N] [MonoidalLeftAction C N] in
theorem boundary_normal (a : Aut (𝟭 M)) (X : C) (m : M) :
    letI := CStarCategory.endAlgebra (F.obj (X ⊙ₗ m))
    Commute (boundary F X m a) (star (boundary F X m a)) := by
  let t := X ⊴ₗ a.asIso.hom.app m
  have ht : t ≫ dagger t = dagger t ≫ t := by
    have p : a.asIso.hom.app m ≫ dagger (a.asIso.hom.app m) =
        dagger (a.asIso.hom.app m) ≫ a.asIso.hom.app m :=
      (a.asIso.hom.naturality (X := m) (Y := m) (dagger (a.asIso.hom.app m))).symm
    unfold t
    rw [acted,← actionHomRight_comp,← actionHomRight_comp,p]
  let u := t ≫ a.asIso.inv.app (X ⊙ₗ m)
  apply End.ext
  change dagger (F.map u) ≫ F.map u = F.map u ≫ dagger (F.map u)
  rw [← h,← F.map_comp,← F.map_comp]
  exact congrArg F.map (normal_comp a.asIso t ht).symm

theorem boundary_commute [F.IsEquivalence] (L : F.LeftLinear C) (a : Aut (𝟭 M)) (X : C) (m : M) :
    Commute (boundary F X m a) (defect L X m) := by
  have n (f : m ⟶ m) :
      F.map (X ⊴ₗ f) ≫ dagger (line L X m) = dagger (line L X m) ≫ X ⊴ₗ F.map f := by
    have e := congrArg dagger (line_nat L X (dagger f))
    rw [← acted,h,h] at e
    simpa only [DaggerCategory.dagger_comp,acted,DaggerCategory.dagger_dagger] using e.symm
  let b := a.asIso.inv.app (X ⊙ₗ m)
  have c (f : F.obj (X ⊙ₗ m) ⟶ F.obj (X ⊙ₗ m)) : f ≫ F.map b = F.map b ≫ f := by
    have e := congrArg F.map (a.asIso.inv.naturality (F.preimage f))
    simpa only [Functor.id_map,F.map_comp,F.map_preimage] using e
  apply End.ext
  change (dagger (line L X m) ≫ line L X m) ≫ F.map (X ⊴ₗ a.asIso.hom.app m ≫ b) =
    F.map (X ⊴ₗ a.asIso.hom.app m ≫ b) ≫ dagger (line L X m) ≫ line L X m
  rw [F.map_comp,Category.assoc (F.map _),← c (dagger _ ≫ _),Category.assoc (dagger _),
    Category.assoc (dagger _),reassoc_of% n]
  erw [reassoc_of% (line_nat L X (a.asIso.hom.app m))]

end Normalization

/-- The normalization applies to arbitrary strong lineators on a dagger
functor. The target action must be bilinear and the endomorphism spaces of
the values finite dimensional. The source needs only a dagger action. -/
theorem normalize {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [UnitaryFusionCategory C] [DaggerCategory M] [Preadditive N] [Linear ℂ N] [CStarCategory N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [DaggerAction C M] [DaggerAction C N]
    [TensorCategory.ActionLinear ℂ C N] {F : M ⥤ N}
    [∀ m, FiniteDimensional ℂ (F.obj m ⟶ F.obj m)]
    (h : PreservesDagger F) (L : F.LeftLinear C) :
    ∃ b : F ≅ F, ∀ (X : C) (m : M), IsCoisometry
      (X ⊴ₗ b.inv.app m ≫ line L X m ≫ b.hom.app (X ⊙ₗ m)) := by
  let := L
  obtain ⟨b, _, hb⟩ := TensorCategory.unitary_lineators_of_dagger (C := C) F h
  refine ⟨b, fun X m => ?_⟩
  let e := (actionLeft N X).mapIso (b.app m).symm ≪≫
    Functor.LeftLinear.μₗIso F X m ≪≫ b.app (X ⊙ₗ m)
  change dagger e.hom ≫ e.hom = 𝟙 _
  rw [show dagger e.hom = e.inv from hb X m, e.inv_hom_id]

variable {C M N : Type*} [Category* C] [Category* M] [Category* N]
  [UnitaryFusionCategory C]
  [Abelian M] [Linear ℂ M]
  [Abelian N] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
variable [CStarCategory M] [CStarCategory N] [DaggerAction C M] [DaggerAction C N]
variable [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
include sM sN

/-- Reutter's unitary module replacement, with the equivariant comparison and
unitary representatives of the essential image. All hom universes may differ. -/
theorem replace_equivalence (E : ModuleEquivalence C M N) :
    ∃ G : ModuleEquivalence C M N, Nonempty (E.toModuleFunctor ≅ G.toModuleFunctor) ∧
      G.toFunctor.Additive ∧ G.toFunctor.Linear ℂ ∧ UnitaryEssSurj G.toFunctor ∧
      PreservesDagger G.toFunctor ∧ ∀ (X : C) (m : M), IsUnitaryIso (Functor.LeftLinear.μₗIso G.toFunctor X m) := by
  let := AdmitsFusion.ofExisting ℂ C
  let := TensorCategory.IsUnitaryFusion.ofExisting C
  let := TensorCategory.IsUnitaryModuleCategory.ofExisting C M sM
  let := TensorCategory.IsUnitaryModuleCategory.ofExisting C N sN
  obtain ⟨G,L,i,⟨a,l,e,p,u⟩,h⟩ :=
    TensorCategory.exists_iso_unitary_leftLinear_of_isEquivalence (C := C) E.toFunctor
  let H : ModuleEquivalence C M N := { toFunctor := G, linear := L }
  exact ⟨H,⟨ModuleFunctor.isoMk i h (IsModuleNatTrans.inv i h)⟩,a,l,unitaryEssSurj G,p,u⟩

/-- Reutter, Theorem 8. The comparison is an isomorphism of module functors. -/
theorem equivalence (E : ModuleEquivalence C M N) :
    ∃ (G : ModuleEquivalence C M N), Nonempty (E.toModuleFunctor ≅ G.toModuleFunctor) ∧
      PreservesDagger G.toFunctor ∧ ∀ (X : C) (m : M), IsUnitaryIso
        (Functor.LeftLinear.μₗIso G.toFunctor X m) := by
  obtain ⟨G,i,_,_,_,p,u⟩ := replace_equivalence sM sN E
  exact ⟨G,i,p,u⟩

end CatLib.Unitary.Modules
