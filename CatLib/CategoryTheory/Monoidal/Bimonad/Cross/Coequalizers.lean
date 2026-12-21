/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:15:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Restriction

/-! # Tensoring and testing natural transformations on free algebras -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D : Type*} [Category* D] {T : Monad C}

theorem iso_of_free {A B : T.Algebra ⥤ D} (τ : A ⟶ B)
    (p : PreservesReflexive A) (q : PreservesReflexive B)
    (h : ∀ X, IsIso (τ.app (T.free.obj X))) (M : T.Algebra) : IsIso (τ.app M) := by
  let f := Monad.FreeCoequalizer.topMap M
  let g := Monad.FreeCoequalizer.bottomMap M
  have := p f g
  have := q f g
  have : IsIso (Functor.whiskerLeft (parallelPair f g) τ) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro j
    cases j
    · exact h (T.obj M.A)
    · exact h M.A
  exact isIso_app_coconePt_of_preservesColimit (parallelPair f g) τ _
    (Monad.beckAlgebraCoequalizer M)

open MonoidalCategory
variable [MonoidalCategory C] [IsBimonad T]
  [HasReflexiveCoequalizers C] (p : PreservesReflexive T.toFunctor)

include p

theorem tensorLeft_preserves (l : ∀ X : C, PreservesReflexive (tensorLeft X))
    (M : T.Algebra) : PreservesReflexive (tensorLeft M) := by
  intro A B f g _
  have q : PreservesReflexive T.forget := PreservesReflexive.forget (T := T) p
  have : PreservesColimit (parallelPair f g) (tensorLeft M ⋙ T.forget) :=
    PreservesReflexive.comp q (l M.A) f g
  have := map_reflexive (tensorLeft M) f g
  let K := parallelPair f g ⋙ tensorLeft M
  have : ReflectsColimit (parallelPair (K.map .left) (K.map .right)) T.forget :=
    (PreservesReflexive.creates (T := T) p
      ((tensorLeft M).map f) ((tensorLeft M).map g)).some.toReflectsColimit
  have : ReflectsColimit K T.forget :=
    reflectsColimit_of_iso_diagram T.forget (diagramIsoParallelPair _).symm
  exact preservesColimit_of_reflects_of_preserves (tensorLeft M) T.forget

theorem tensorRight_preserves (r : ∀ X : C, PreservesReflexive (tensorRight X))
    (M : T.Algebra) : PreservesReflexive (tensorRight M) := by
  intro A B f g _
  have q : PreservesReflexive T.forget := PreservesReflexive.forget (T := T) p
  have : PreservesColimit (parallelPair f g) (tensorRight M ⋙ T.forget) :=
    PreservesReflexive.comp q (r M.A) f g
  have := map_reflexive (tensorRight M) f g
  let K := parallelPair f g ⋙ tensorRight M
  have : ReflectsColimit (parallelPair (K.map .left) (K.map .right)) T.forget :=
    (PreservesReflexive.creates (T := T) p
      ((tensorRight M).map f) ((tensorRight M).map g)).some.toReflectsColimit
  have : ReflectsColimit K T.forget :=
    reflectsColimit_of_iso_diagram T.forget (diagramIsoParallelPair _).symm
  exact preservesColimit_of_reflects_of_preserves (tensorRight M) T.forget

end CatLib.Bimonad.Cross
