/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:57:46 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.MonoidalMonadicity

/-! # The monoidal equivalence of adjunctions under crude monadicity -/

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
set_option backward.isDefEq.respectTransparency false

variable [ProjectionFormula a] [HasReflexiveCoequalizers C] [Polyad.TensorExact C]
attribute [local instance] strength exact_monad monoidal free forget

section
attribute [local instance] comparison

/-- Theorem E. The two comparison triangles are monoidal. -/
theorem algebra_comparison :
    (T).adj.IsMonoidal ∧ ProjectionFormula (T).adj ∧
    (Monad.comparisonForget a).hom.IsMonoidal ∧
    (eqToIso (Monad.left_comparison a)).hom.IsMonoidal :=
  ⟨adjunction _,projection _,forget_square a,free_square a⟩

end

variable [HasReflexiveCoequalizers D] [Polyad.TensorExact D]
  [Monad.PreservesColimitOfIsReflexivePair R] [R.ReflectsIsomorphisms]
attribute [local instance] equivalence monoidalComparison

/-- Theorem F. The comparison equivalence is monoidal with its canonical inverse. -/
theorem crude_monadicity :
    let e := (K).asEquivalence
    letI : e.functor.Monoidal := monoidalComparison a
    letI := e.inverseMonoidal
    e.IsMonoidal ∧ (Monad.comparisonForget a).hom.IsMonoidal ∧
      (eqToIso (Monad.left_comparison a)).hom.IsMonoidal := by
  intro e
  let : e.functor.Monoidal := monoidalComparison a
  let := e.inverseMonoidal
  exact ⟨by infer_instance,forget_square a,free_square a⟩

end CatLib.MonoidalEM
