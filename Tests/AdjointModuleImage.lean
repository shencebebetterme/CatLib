/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:57:16 +08:00
-/
import CatLib.FusionCategory.DominantModuleImage

/-! # Tensor comparison on all right modules, without connectedness -/

open CatLib CatLib.TensorFunctor CatLib.AdjunctionRetracts CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal] {B : D} [MonObj B]

example [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
    (h : IsEtaleAlgebraObject B) :
    (RightModules.mapAlgebra R B).IsEquivalence :=
  dom.laxImage_rightAdjoint a h

example [BraidedCategory C] [F.Braided] [F.Linear k] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F) (h : IsEtaleAlgebraObject B) :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    ∃ E : RightModules B ≌ RightModules (R.mapMon.obj (Mon.mk B)).X,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      E.functor ⋙ (rightModuleMonad (R.mapMon.obj (Mon.mk B)).X).forget =
        (rightModuleMonad B).forget ⋙ R := by
  let := h.1
  let := (h.rightAdjoint (k := k) a).1
  obtain ⟨eq, lin, ten⟩ := dom.rightModules_rightAdjoint a h
  exact ⟨(RightModules.laxImage R (Mon.mk B)).asEquivalence, lin, ten, rfl⟩

example [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] (B : Mon D) (X : C) :
    IsIso (freeComparison (RightModules.laxImage R B)
      (rightModuleMonad (R.mapMon.obj B).X).adj (a.comp (rightModuleMonad B.X).adj) X) :=
  RightModules.freeComparison_isIso a B X

#print axioms CatLib.RightModules.laxImage_isEquivalence
#print axioms CatLib.RightModules.laxImageMonoidalOfAdjoint
#print axioms CatLib.IsDominant.rightModules_rightAdjoint
