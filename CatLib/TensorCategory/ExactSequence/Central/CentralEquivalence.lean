/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:04:26 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.CentralMonad
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Isomorphic
public import CatLib.TensorCategory.ExactSequence.Central.ComparisonEquivalence

/-! # The monoidal comparison with right modules over the induced algebra -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000

variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] MonoidalKleisli.ofAdjunction
local notation "T" => a.toMonad
local notation "K" => Monad.comparison a
local notation "M" => Mon.X (inducedUnitAlgebra a)
local notation "P" => rightModuleMonad (M)
set_option backward.isDefEq.respectTransparency false

variable [ProjectionFormula a]

@[instance_reducible, local instance] def centralMonad : IsMonoidalMonad (P) :=
  pullMonad (centralIso a)

theorem central_monoidal : (MonadIso.toNatIso (centralIso a)).hom.IsMonoidal :=
  pullMonad_monoidal (centralIso a)

attribute [local instance] central_monoidal strength

theorem central_strength : InvertibleStrength (P) :=
  change_strength (centralIso a)

/-- The functor to modules with its actual action, before imposing exactness. -/
def toModules := (K) ⋙ (centralEquiv a).functor

theorem module_action (V : D) :
    ((toModules a).obj V).a = act a V :=
  induced_action a V

theorem module_map {V W : D} (f : V ⟶ W) :
    ((toModules a).map f).f = R.map f := rfl

variable [HasReflexiveCoequalizers C] [Polyad.TensorExact C]
attribute [local instance] central_strength exact_monad monoidal forget free

@[instance_reducible, local instance] def centralStrong : (centralEquiv a).functor.Monoidal :=
  changeMonoidal (centralIso a)

theorem central_equivalence :
    letI := (centralEquiv a).inverseMonoidal
    (centralEquiv a).IsMonoidal := by
  let := (centralEquiv a).inverseMonoidal
  infer_instance

section
attribute [local instance] comparison

@[instance_reducible] def toModulesLax : (toModules a).LaxMonoidal :=
  (inferInstance : ((K) ⋙ (centralEquiv a).functor).LaxMonoidal)

theorem module_tensor (V W : D) :
    letI := toModulesLax a
    q ((toModules a).obj V) ((toModules a).obj W) ≫ (μ (toModules a) V W).f = μ R V W := by
  change q _ _ ≫ (changeTensor (centralIso a) ((K).obj V) ((K).obj W)).f ≫
    (μ (K) V W).f = _
  rw [change_fac_assoc,comparison_tensor]

end

variable [HasReflexiveCoequalizers D] [Polyad.TensorExact D]
  [Monad.PreservesColimitOfIsReflexivePair R] [R.ReflectsIsomorphisms]
attribute [local instance] equivalence monoidalComparison

@[instance_reducible] def moduleStrong : (toModules a).Monoidal :=
  (inferInstance : ((K) ⋙ (centralEquiv a).functor).Monoidal)

omit [HasReflexiveCoequalizers C] [Polyad.TensorExact C] [Polyad.TensorExact D] in
theorem module_equivalence : (toModules a).IsEquivalence :=
  (inferInstance : ((K) ⋙ (centralEquiv a).functor).IsEquivalence)

end CatLib.MonoidalEM
