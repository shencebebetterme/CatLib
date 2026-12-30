/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:38:45 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.ModuleCategory.Properties
public import CatLib.CategoryTheory.Semisimple.Projective

public import CatLib.TensorCategory.ModuleCategory.ActionFunctors
public import CatLib.TensorCategory.Module.AutomaticAdditivity
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Additivity and scalar linearity from a strong lineator -/

@[expose] public section
namespace CatLib.TensorCategory.ActionLinear
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

/-- Linearity in the acting variable and a biproduct of two copies of the
unit force every strong module functor to be additive and linear. -/
theorem automatic (k : Type*) [CommSemiring k] (C : Type*) {M N : Type*}
    [Category* C] [Category* M] [Category* N]
    [Preadditive C] [Preadditive M] [Preadditive N] [Linear k C] [Linear k M] [Linear k N]
    [MonoidalCategory C] [HasBinaryBiproduct (𝟙_ C) (𝟙_ C)]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [ActionLinear k C M] [ActionLinear k C N] (F : M ⥤ N) [F.LeftLinear C] :
    F.Additive ∧ F.Linear k := by
  let L : ModuleFunctor C M N := {toFunctor := F}
  have : ∀ m : M, (actionRight C m).Additive := additive_actionRight k
  have : ∀ n : N, (actionRight C n).Additive := additive_actionRight k
  have : ∀ m : M, (actionRight C m).Linear k := linear_actionRight k
  have : ∀ n : N, (actionRight C n).Linear k := linear_actionRight k
  exact ⟨L.additiveOfAction, ModuleFunctor.linearOfAction k L⟩

end CatLib.TensorCategory.ActionLinear

namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction

section Linear
variable (k C M : Type*) [Field k] [Category* C] [Category* M]
  [MonoidalCategory C] [Abelian C] [Linear k C] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

/-- The exact, linear action also gives the unbundled module-category laws. -/
theorem IsModuleCategory.ofExisting : CatLib.TensorCategory.IsModuleCategory k C M where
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

end CatLib.TensorCategory

namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits TensorCategory

variable (k : Type*) [Field k] {C M N : Type*}
    [Category* C] [Category* M] [Category* N]
    [Abelian C] [Abelian M] [Abelian N] [Linear k C] [Linear k M] [Linear k N]
    [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [LinearModuleCategory C M k] [LinearModuleCategory C N k]

/-- A strong lineator between linear module categories forces automatic
additivity and linearity of the underlying functor. -/
theorem additive_linear (F : ModuleFunctor C M N) :
    F.toFunctor.Additive ∧ F.toFunctor.Linear k := by
  let := IsModuleCategory.ofExisting k C M
  let := IsModuleCategory.ofExisting k C N
  have := Abelian.hasFiniteBiproducts (C := C)
  have := Limits.hasBinaryBiproducts_of_finite_biproducts C
  exact ActionLinear.automatic k C F.toFunctor

/-- With semisimple source, every strong module functor already belongs
to the right exact linear functor category. -/
theorem rightExact_of_semisimple (s : ∀ m : M, IsFiniteSemisimple m)
    (F : ModuleFunctor C M N) : rightExactModuleFunctor C M N k F := by
  obtain ⟨a,l⟩ := additive_linear k F
  exact ⟨(Semisimple.exact_of_semisimple s F.toFunctor).2, l⟩

end CatLib.ModuleFunctor
