/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:41:04 +08:00
-/
module

public import CatLib.QuantumTopology.CStarTensor
public import CatLib.FusionCategory.Unitarity.Actions
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import Canon.CategoryTheory.Monoidal.Module.Transformation
public import Canon.TensorCat.CStarModule
public import Canon.TensorCat.Unitary.ModuleEquivalence
import Canon.TensorCat.Unitary.ModuleEquivalence.Proofs

/-! # Comparing module actions and lifting equivalences

The two conventions for module transformations use inverse lineators.
Converting this square also transports the comparison isomorphism.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace CatLib.QuantumTopology
open Unitary.Modules

section Linear
variable (k C M : Type*) [Field k] [Category* C] [Category* M]
  [MonoidalCategory C] [Abelian C] [Linear k C] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

theorem isModuleCategory : TensorCat.IsModuleCategory k C M where
  toIsLocallyFinite := locallyFinite (C := M) k
  add_actionHomLeft {_ _} f g m := by
    let := Functor.additive_of_preserves_binary_products (actionRight C m)
    exact (actionRight C m).map_add
  actionHomRight_add X {_ _} f g := (actionLeft M X).map_add
  smul_actionHomLeft r {_ _} f m := (actionRight C m).map_smul r f
  actionHomRight_smul r X {_ _} f := (actionLeft M X).map_smul r f
  preservesFiniteLimits_actionRight := LinearModuleCategory.leftExact_right (k := k)
  preservesFiniteColimits_actionRight := LinearModuleCategory.rightExact_right (k := k)

end Linear

theorem moduleTransformation_iff (C : Type*) [Category* C] [MonoidalCategory C]
    {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C] (a : F ⟶ G) :
    NatTrans.IsLeftModuleTransformation C a ↔ IsModuleNatTrans C a := by
  constructor
  · intro h X m
    rw [← cancel_mono (δₗ G X m),Category.assoc,← h X m,μₗ_comp_δₗ_assoc,
      Category.assoc,μₗ_comp_δₗ,Category.comp_id]
  · intro h X m
    rw [← cancel_mono (μₗ G X m),Category.assoc,← h X m,δₗ_comp_μₗ_assoc,
      Category.assoc,δₗ_comp_μₗ,Category.comp_id]

theorem isCStarModule (C M : Type*) [Category* C] [Category* M] [UnitaryFusionCategory C]
    [Abelian M] [Linear ℂ M] [CStarCategory M] [MonoidalLeftAction C M]
    [DaggerAction C M] [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ]
    (ss : ∀ m : M, IsFiniteSemisimple m) :
    letI := isFusion ℂ C
    letI := tensorDagger C
    letI := isCStarFusion C
    letI := tensorDagger M
    TensorCat.IsCStarModuleCategory C M := by
  let := isFusion ℂ C
  let := tensorDagger C
  let := isCStarFusion C
  let := tensorDagger M
  refine { isModuleCategory ℂ C M with
    finite_semisimple := ⟨finiteAbelian (C := M) ℂ, ⟨fun m => (semisimple_iff M m).mpr (ss m)⟩⟩
    eq_zero_of_dagger_comp_self := fun f => (CStarCategory.dagger_comp_eq_zero_iff f).mp
    cstarPositive := fun ⦃_ _⦄ f => CStarCategory.comp_dagger_positive f
    dagger_actionAssocIso := DaggerAction.assoc
    dagger_actionUnitIso := DaggerAction.unit
    dagger_actionHom := ?_ }
  intro X Y m n f g
  change dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g
  rw [actionHom_def, DaggerCategory.dagger_comp, DaggerAction.acting, DaggerAction.acted,
    actionHom_def']

end CatLib.QuantumTopology

namespace CatLib.Unitary.Modules
open QuantumTopology

/-- Reutter's unitary module replacement, with the equivariant comparison and
unitary representatives of the essential image. All hom universes may differ. -/
theorem replace_equivalence {C M N : Type*} [Category* C] [Category* M] [Category* N]
    [UnitaryFusionCategory C] [Abelian M] [Linear ℂ M] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [CStarCategory M] [CStarCategory N] [DaggerAction C M] [DaggerAction C N]
    [FiniteAbelianCategory ℂ M] [FiniteAbelianCategory ℂ N]
    [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
    (sM : ∀ m : M, IsFiniteSemisimple m) (sN : ∀ n : N, IsFiniteSemisimple n)
    (E : ModuleEquivalence C M N) :
    ∃ G : ModuleEquivalence C M N, Nonempty (E.toModuleFunctor ≅ G.toModuleFunctor) ∧
      G.toFunctor.Additive ∧ G.toFunctor.Linear ℂ ∧ UnitaryEssSurj G.toFunctor ∧
      PreservesDagger G.toFunctor ∧ ∀ (X : C) (m : M), IsUnitaryIso (μₗIso G.toFunctor X m) := by
  let := isFusion ℂ C
  let := tensorDagger C
  let := isCStarFusion C
  let := tensorDagger M
  let := tensorDagger N
  let := isCStarModule C M sM
  let := isCStarModule C N sN
  let := Functor.additive_of_preserves_binary_products E.toFunctor
  let := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  obtain ⟨G,L,i,⟨a,l,e,p,u⟩,q⟩ :=
    (TensorCat.exists_moduleIso_isUnitaryModuleEquivalence_proved (C := C) (M := M) (N := N)).1 E.toFunctor
  let H : ModuleEquivalence C M N := { toFunctor := G, linear := L }
  have h := (moduleTransformation_iff C i.hom).mp q
  exact ⟨H,⟨ModuleFunctor.isoMk i h (IsModuleNatTrans.inv i h)⟩,a,l,unitaryEssSurj G,
    fun f => p f,u⟩

end CatLib.Unitary.Modules
