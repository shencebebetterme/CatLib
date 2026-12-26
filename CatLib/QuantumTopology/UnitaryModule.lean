/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:41:04 +08:00
-/
module

public import CatLib.QuantumTopology.CStarTensor
public import CatLib.FusionCategory.Unitarity.Actions
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.Transformation
public import CatLib.TensorCategory.UnitaryEquivalence
public import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence
import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence.Theorems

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

theorem isModuleCategory : CatLib.TensorCategory.IsModuleCategory k C M where
  toAdmitsLocallyFinite := AdmitsLocallyFinite.ofExisting (C := M) k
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
    letI := AdmitsFusion.ofExisting ℂ C
    letI := isUnitaryFusion C
    CatLib.TensorCategory.IsUnitaryModuleCategory C M := by
  let := AdmitsFusion.ofExisting ℂ C
  let := isUnitaryFusion C
  refine { isModuleCategory ℂ C M with
    finite_semisimple := ⟨AdmitsFiniteAbelian.ofExisting (C := M) ℂ, ⟨fun m => (hasSimpleBiproduct_iff m).mpr (ss m)⟩⟩
    positive := inferInstance
    toDaggerAction := inferInstance }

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
  let := AdmitsFusion.ofExisting ℂ C
  let := isUnitaryFusion C
  let := isCStarModule C M sM
  let := isCStarModule C N sN
  let := Functor.additive_of_preserves_binary_products E.toFunctor
  let := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  obtain ⟨G,L,i,⟨a,l,e,p,u⟩,q⟩ :=
    (CatLib.TensorCategory.exists_moduleIso_isUnitaryModuleEquivalence_proved (C := C) (M := M) (N := N)).1 E.toFunctor
  let H : ModuleEquivalence C M N := { toFunctor := G, linear := L }
  have h := (moduleTransformation_iff C i.hom).mp q
  exact ⟨H,⟨ModuleFunctor.isoMk i h (IsModuleNatTrans.inv i h)⟩,a,l,unitaryEssSurj G,
    fun f => p f,u⟩

end CatLib.Unitary.Modules
