/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:39:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.System
public import Mathlib.CategoryTheory.Monad.Limits

/-! # Coreflexive equalizers in a category of coalgebras -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]

theorem map_coreflexive (F : C ⥤ D) {A B : C} (f g : A ⟶ B) [IsCoreflexivePair f g] :
    IsCoreflexivePair (F.map f) (F.map g) := by
  obtain ⟨s, hf, hg⟩ := IsCoreflexivePair.common_retraction f g
  exact IsCoreflexivePair.mk' (F.map s) (by rw [← F.map_comp,hf,F.map_id])
    (by rw [← F.map_comp,hg,F.map_id])

namespace PreservesCoreflexive

theorem diagram {F : C ⥤ D} (p : PreservesCoreflexive F)
    (K : WalkingParallelPair ⥤ C)
    (h : IsCoreflexivePair (K.map .left) (K.map .right)) : PreservesLimit K F := by
  have := p (K.map .left) (K.map .right)
  exact preservesLimit_of_iso_diagram F (diagramIsoParallelPair K).symm

variable {T : Comonad C} (p : PreservesCoreflexive (T : C ⥤ C))
include p

theorem creates {A B : T.Coalgebra} (f g : A ⟶ B) [IsCoreflexivePair f g] :
    Nonempty (CreatesLimit (parallelPair f g) T.forget) := by
  have h := map_coreflexive T.forget f g
  have := p.diagram (parallelPair f g ⋙ T.forget) h
  have := p.diagram ((parallelPair f g ⋙ T.forget) ⋙ (T : C ⥤ C))
    (map_coreflexive (T : C ⥤ C) (T.forget.map f) (T.forget.map g))
  exact ⟨Comonad.forgetCreatesLimit (parallelPair f g)⟩

variable [HasCoreflexiveEqualizers C]

omit p in
theorem exists_map {A B : T.Coalgebra} (f g : A ⟶ B) [IsCoreflexivePair f g] :
    HasLimit (parallelPair f g ⋙ T.forget) := by
  have := map_coreflexive T.forget f g
  let K := parallelPair f g ⋙ T.forget
  have : HasLimit (parallelPair (K.map .left) (K.map .right)) :=
    HasCoreflexiveEqualizers.has_eq (T.forget.map f) (T.forget.map g)
  exact hasLimit_of_iso (diagramIsoParallelPair _).symm

theorem coalgebras : HasCoreflexiveEqualizers T.Coalgebra where
  has_eq _ _ f g _ := by
    let := (p.creates f g).some
    have := exists_map f g
    exact hasLimit_of_created _ T.forget

theorem forget : PreservesCoreflexive T.forget := by
  intro A B f g _
  let := (p.creates f g).some
  have := exists_map f g
  exact preservesLimit_of_createsLimit_and_hasLimit _ T.forget

end PreservesCoreflexive
end CatLib.Bimonad
