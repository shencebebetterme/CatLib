/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:57:15 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.AlgebraComparison
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Generation

/-! # Crude monoidal monadicity -/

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

section
omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
variable [HasReflexiveCoequalizers D] [Monad.PreservesColimitOfIsReflexivePair R]

theorem comparison_exact [Monad.PreservesColimitOfIsReflexivePair a.toMonad.toFunctor] :
    Monad.PreservesColimitOfIsReflexivePair (K) where
  out _ _ f g _ := by
    have w := ReflexiveQuotient.chosen f g
    let := pair (K) f g
    let := creates ((K).map f) ((K).map g)
    apply preservesColimit_of_preserves_colimit_cocone w.colimit.some
    refine (isColimitMapCoconeCoforkEquiv (K) w.condition).symm ?_
    apply isColimitOfIsColimitCoforkMap (T).forget
    exact (w.map R).colimit.some

variable [R.ReflectsIsomorphisms]

include a in
theorem generated : Generated F := by
  intro X
  have p := Monad.MonadicityInternal.main_pair_reflexive a ((K).obj X)
  change IsReflexivePair (F.map (R.map (a.counit.app X))) (a.counit.app (F.obj (R.obj X))) at p
  let : ReflectsColimit (parallelPair (F.map (R.map (a.counit.app X)))
      (a.counit.app (F.obj (R.obj X)))) R := reflectsColimit_of_reflectsIsomorphisms _ R
  exact ⟨R.obj (F.obj (R.obj X)),R.obj X,_,_,a.counit.app X,p,a.counit_naturality _,
    ⟨Monad.MonadicityInternal.counitCoequalizerOfReflectsCoequalizer a X⟩⟩

theorem equivalence : (K).IsEquivalence :=
  (Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms a).eqv

end

variable [HasReflexiveCoequalizers C] [Polyad.TensorExact C] [InvertibleStrength a.toMonad]
attribute [local instance] exact_monad monoidal free forget adjunction

attribute [local instance] comparison tensor_exact

theorem unit_isIso : IsIso (ε (K)) := by
  have : IsIso (ε (K) ≫ (K).map (ε F)) := by rw [unit_square]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((K).map (ε F))

theorem tensor_free_isIso (X Y : C) : IsIso (μ (K) (F.obj X) (F.obj Y)) := by
  have : IsIso (μ (K) (F.obj X) (F.obj Y) ≫ (K).map (μ F X Y)) := by
    rw [tensor_square]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((K).map (μ F X Y))

variable [HasReflexiveCoequalizers D] [Polyad.TensorExact D]
  [Monad.PreservesColimitOfIsReflexivePair R]

/-- Lemma 6.19, by descent in each argument of the tensorator. -/
@[instance_reducible] def strong (h : Generated F) : (K).Monoidal := by
  let := comparison_exact a
  let := unit_isIso a
  let := tensor_isIso (K) h (tensor_free_isIso a)
  exact Functor.Monoidal.ofLaxMonoidal (K)

variable [R.ReflectsIsomorphisms]

@[instance_reducible] def monoidalComparison : (K).Monoidal :=
  strong a (generated a)

end CatLib.MonoidalEM
