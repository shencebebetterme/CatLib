/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:42:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Quotient
public import Mathlib.CategoryTheory.Monad.Limits

/-! # Reflexive coequalizers created by the Eilenberg–Moore forgetful functor -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Limits
variable {C : Type*} [Category* C] {T : Monad C}
set_option backward.isDefEq.respectTransparency false

variable [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]

theorem pair {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
    {X Y : D} (f g : X ⟶ Y) [IsReflexivePair f g] : IsReflexivePair (F.map f) (F.map g) := by
  obtain ⟨s,sf,sg⟩ := IsReflexivePair.common_section f g
  exact IsReflexivePair.mk' (F.map s) (by rw [← F.map_comp,sf,F.map_id])
    (by rw [← F.map_comp,sg,F.map_id])

section
variable {X Y : T.Algebra} (f g : X ⟶ Y) [IsReflexivePair f g]

@[instance_reducible] def creates : CreatesColimit (parallelPair f g) T.forget := by
  let : IsReflexivePair f.f g.f := pair T.forget f g
  let : PreservesColimit (parallelPair f g ⋙ T.forget) T.toFunctor := by
    refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ T.toFunctor
      (diagramIsoParallelPair (parallelPair f g ⋙ T.forget)).symm ?_
    exact inferInstanceAs (PreservesColimit (parallelPair f.f g.f) T.toFunctor)
  let : PreservesColimit ((parallelPair f g ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor := by
    refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ T.toFunctor
      (diagramIsoParallelPair ((parallelPair f g ⋙ T.forget) ⋙ T.toFunctor)).symm ?_
    let : IsReflexivePair (T.map f.f) (T.map g.f) := pair T.toFunctor _ _
    exact inferInstanceAs (PreservesColimit (parallelPair (T.map f.f) (T.map g.f)) T.toFunctor)
  exact Monad.forgetCreatesColimit _

omit [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] in
theorem mapped [HasReflexiveCoequalizers C] : HasColimit (parallelPair f g ⋙ T.forget) := by
  let : IsReflexivePair f.f g.f := pair T.forget f g
  refine @hasColimit_of_iso _ _ _ _ _ _ ?_ (diagramIsoParallelPair (parallelPair f g ⋙ T.forget))
  exact inferInstanceAs (HasCoequalizer f.f g.f)

end

variable [HasReflexiveCoequalizers C]

theorem has (T : Monad C) [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] :
    HasReflexiveCoequalizers T.Algebra where
  has_coeq {X Y} f g _ := by
    let := creates f g
    let := mapped f g
    exact hasColimit_of_created _ T.forget

theorem preserves (T : Monad C) [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] :
    Monad.PreservesColimitOfIsReflexivePair T.forget where
  out _ _ f g _ := by
    let := creates f g
    let := mapped f g
    infer_instance

theorem underlying {X Y Z : T.Algebra} {f g : X ⟶ Y} {p : Y ⟶ Z}
    (q : ReflexiveQuotient f g p) : ReflexiveQuotient f.f g.f p.f := by
  let := preserves T
  exact q.map T.forget

end CatLib.MonoidalEM
