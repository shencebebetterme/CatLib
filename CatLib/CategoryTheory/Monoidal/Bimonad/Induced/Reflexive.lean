/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:53:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Coreflexive
public import Mathlib.CategoryTheory.Monad.Limits

/-! # Reflexive coequalizers in a category of algebras -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]

def PreservesReflexive (F : C ⥤ D) : Prop :=
  ∀ {A B : C} (f g : A ⟶ B) [IsReflexivePair f g], PreservesColimit (parallelPair f g) F

theorem map_reflexive (F : C ⥤ D) {A B : C} (f g : A ⟶ B) [IsReflexivePair f g] :
    IsReflexivePair (F.map f) (F.map g) := by
  obtain ⟨s, hf, hg⟩ := IsReflexivePair.common_section f g
  exact IsReflexivePair.mk' (F.map s) (by rw [← F.map_comp,hf,F.map_id])
    (by rw [← F.map_comp,hg,F.map_id])

namespace PreservesReflexive

theorem diagram {F : C ⥤ D} (p : PreservesReflexive F)
    (K : WalkingParallelPair ⥤ C)
    (h : IsReflexivePair (K.map .left) (K.map .right)) : PreservesColimit K F := by
  have := p (K.map .left) (K.map .right)
  exact preservesColimit_of_iso_diagram F (diagramIsoParallelPair K).symm

variable {T : Monad C} (p : PreservesReflexive (T : C ⥤ C))
include p

theorem creates {A B : T.Algebra} (f g : A ⟶ B) [IsReflexivePair f g] :
    Nonempty (CreatesColimit (parallelPair f g) T.forget) := by
  have h := map_reflexive T.forget f g
  have := p.diagram (parallelPair f g ⋙ T.forget) h
  have := p.diagram ((parallelPair f g ⋙ T.forget) ⋙ (T : C ⥤ C))
    (map_reflexive (T : C ⥤ C) (T.forget.map f) (T.forget.map g))
  exact ⟨Monad.forgetCreatesColimit (parallelPair f g)⟩

variable [HasReflexiveCoequalizers C]

omit p in
theorem exists_map {A B : T.Algebra} (f g : A ⟶ B) [IsReflexivePair f g] :
    HasColimit (parallelPair f g ⋙ T.forget) := by
  have := map_reflexive T.forget f g
  let K := parallelPair f g ⋙ T.forget
  have : HasColimit (parallelPair (K.map .left) (K.map .right)) :=
    HasReflexiveCoequalizers.has_coeq (T.forget.map f) (T.forget.map g)
  exact hasColimit_of_iso (diagramIsoParallelPair _)

theorem algebras : HasReflexiveCoequalizers T.Algebra where
  has_coeq _ _ f g _ := by
    let := (p.creates f g).some
    have := exists_map f g
    exact hasColimit_of_created _ T.forget

theorem forget : PreservesReflexive T.forget := by
  intro A B f g _
  let := (p.creates f g).some
  have := exists_map f g
  exact preservesColimit_of_createsColimit_and_hasColimit _ T.forget

end PreservesReflexive
variable {E : Type*} [Category* E] {F : C ⥤ D} {G : D ⥤ E}

theorem PreservesCoreflexive.comp (p : PreservesCoreflexive F) (q : PreservesCoreflexive G) :
    PreservesCoreflexive (F ⋙ G) := by
  intro A B f g _
  have := p f g
  have := q.diagram (parallelPair f g ⋙ F) (map_coreflexive F f g)
  infer_instance

theorem PreservesReflexive.comp (p : PreservesReflexive F) (q : PreservesReflexive G) :
    PreservesReflexive (F ⋙ G) := by
  intro A B f g _
  have := p f g
  have := q.diagram (parallelPair f g ⋙ F) (map_reflexive F f g)
  infer_instance

end CatLib.Bimonad
