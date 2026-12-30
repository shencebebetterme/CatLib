/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:57:16 +08:00
-/
import CatLib.TensorCategory.Dominance.ModuleImage

/-! # Tensor comparison on all right modules, without separability -/

open CatLib CatLib.TensorFunctor CatLib.AdjunctionRetracts CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D]
    {F : C ⥤ D} {R : D ⥤ C} [R.LaxMonoidal] {B : D} [MonObj B]

omit [R.LaxMonoidal] in
example [F.Monoidal] (a : F ⊣ R) (dom : IsDominant F) (P : D) [Projective P] :
    R.Faithful ∧ Limits.PreservesFiniteColimits R ∧ Projective (F.obj (R.obj P)) :=
  ⟨dom.faithful_rightAdjoint a, dom.rightAdjoint_preservesFiniteColimits k a,
    dom.projective_counit_source k a P⟩

example [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F) :
    (RightModules.mapAlgebra R B).IsEquivalence :=
  dom.laxImage_rightAdjoint (k := k) a B

example [BraidedCategory C] [BraidedCategory D] [F.Braided] [F.Linear k] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F) [IsCommMonObj B] :
    letI := rightAdjoint_comm a B
    ∃ E : RightModules B ≌ RightModules (R.mapMon.obj (Mon.mk B)).X,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      E.functor ⋙ (rightModuleMonad (R.mapMon.obj (Mon.mk B)).X).forget =
        (rightModuleMonad B).forget ⋙ R := by
  let := rightAdjoint_comm a B
  obtain ⟨eq, lin, ten⟩ := dom.rightModules_rightAdjoint (k := k) a B
  exact ⟨(RightModules.laxImage R (Mon.mk B)).asEquivalence, lin, ten, rfl⟩

example [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal] (B : Mon D) (X : C) :
    IsIso (freeComparison (RightModules.laxImage R B)
      (rightModuleMonad (R.mapMon.obj B).X).adj (a.comp (rightModuleMonad B.X).adj) X) :=
  RightModules.freeComparison_isIso a B X

#print axioms CatLib.RightModules.laxImage_isEquivalence
#print axioms CatLib.RightModules.laxImageMonoidalOfAdjoint
#print axioms CatLib.IsDominant.rightModules_rightAdjoint

#print axioms CatLib.RightModules.laxImage_isEquivalence_of_preservesCoequalizers
#print axioms CatLib.RightModules.laxImageMonoidalOfPreservesCoequalizers
