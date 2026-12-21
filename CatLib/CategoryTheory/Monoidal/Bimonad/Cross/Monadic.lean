/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:03:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Extension

/-! # The three criteria for cross quotientability -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] {T P : Monad C} (f : T ⟶ P)
local notation "R" => Monad.algebraFunctorOfMonadHom f

theorem split {A B : P.Algebra} (g h : A ⟶ B) [(R).IsSplitPair g h] :
    HasCoequalizer g h ∧ PreservesColimit (parallelPair g h) (R) := by
  have s : P.forget.IsSplitPair g h :=
    map_is_split_pair T.forget ((R).map g) ((R).map h)
  let := Monad.createsGSplitCoequalizersOfMonadic P.forget g h
  have : HasColimit (parallelPair g h ⋙ P.forget) := by
    rw [hasColimit_iff_of_iso (diagramIsoParallelPair _)]
    exact inferInstanceAs (HasCoequalizer (P.forget.map g) (P.forget.map h))
  have : PreservesColimit (parallelPair g h) ((R) ⋙ T.forget) :=
    preservesColimit_of_createsColimit_and_hasColimit _ P.forget
  let K := parallelPair g h ⋙ (R)
  have : ReflectsColimit (parallelPair (K.map .left) (K.map .right)) T.forget :=
    (Monad.createsGSplitCoequalizersOfMonadic T.forget ((R).map g) ((R).map h)).toReflectsColimit
  have : ReflectsColimit (parallelPair g h ⋙ (R)) T.forget :=
    reflectsColimit_of_iso_diagram T.forget (diagramIsoParallelPair _).symm
  exact ⟨hasColimit_of_created _ P.forget,preservesColimit_of_reflects_of_preserves (R) T.forget⟩

theorem monadic {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ (R)) :
    (Monad.comparison a).IsEquivalence := by
  have : ((R) ⋙ T.forget).ReflectsIsomorphisms := P.forget_reflects_iso
  have := reflectsIsomorphisms_of_comp (R) T.forget
  have : Monad.HasCoequalizerOfIsSplitPair (R) := ⟨fun g h _ => (split f g h).1⟩
  let : Monad.PreservesColimitOfIsSplitPair (R) := ⟨fun g h _ => (split f g h).2⟩
  exact (Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms a).eqv

/-- Lemma 4.9. -/
theorem criteria : (Nonempty (MonadicRightAdjoint (R)) ↔ (R).IsRightAdjoint) ∧
    ((R).IsRightAdjoint ↔ HasPairs f) := by
  refine ⟨⟨fun ⟨m⟩ => ⟨m.L,⟨m.adj⟩⟩,?_⟩,⟨?_,fun h => ⟨_,⟨adj f h⟩⟩⟩⟩
  · rintro ⟨L,⟨a⟩⟩
    exact ⟨⟨L,a,monadic f a⟩⟩
  · rintro ⟨L,⟨a⟩⟩
    exact hasPairs_of_adj f a

/-- Remark 4.10. -/
theorem hasPairs [HasReflexiveCoequalizers C] (p : PreservesReflexive P.toFunctor) :
    HasPairs f := by
  have := PreservesReflexive.algebras (T := P) p
  intro M
  infer_instance

end CatLib.Bimonad.Cross
