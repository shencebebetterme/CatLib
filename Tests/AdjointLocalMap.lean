/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:07:57 +08:00
-/
import CatLib.TensorCategory.Dominance.LocalImage
import CatLib.FusionCategory.DominantRetracts
import CatLib.FusionCategory.Witt.GluingTransport

/-! # The right-adjoint comparison on local modules and their carriers -/

open CatLib CatLib.TensorFunctor CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

example {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [MultifusionCategory k D] {F : C ⥤ D} [F.Monoidal]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F) (X Y : D) :
    IsSplitEpi (Functor.LaxMonoidal.μ R X Y) :=
  splitEpi_tensorator_of_retracts a (dom.exists_retract k) X Y

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
    {B : D} [MonObj B] [IsCommMonObj B]

section
include a dom

example (X Y : D) : Epi (Functor.LaxMonoidal.μ R X Y) :=
  dom.epi_tensorator (k := k) a X Y

example :
    letI := rightAdjoint_comm a B
    ∃ (E : LinearBraidedEquivalence k (LocalModules B)
        (LocalModules (R.mapMon.obj (Mon.mk B)).X))
      (u : LocalModules.forget B ⋙ R ≅
        E.equiv.functor ⋙ LocalModules.forget (R.mapMon.obj (Mon.mk B)).X),
      u.hom.IsMonoidal ∧ ∀ M, (E.equiv.functor.obj M).obj.A = R.obj M.obj.A := by
  let := rightAdjoint_comm a B
  exact ⟨dom.localModuleImage a B, dom.localModuleImageForgetIso a B,
    dom.localModuleImageForgetIso_monoidal a B, fun _ => rfl⟩

end

-- Both routes produce the same braided structure by proof irrelevance.
example {A : C} [MonObj A] [IsCommMonObj A] (sep : IsSeparableAlgebraObject A)
    [Limits.PreservesColimitsOfShape Limits.WalkingParallelPair F] :
    LocalModules.mapBraidedOfPreservesCoequalizers F A = LocalModules.mapBraided F sep :=
  rfl

#print axioms CatLib.TensorFunctor.splitEpi_tensorator_of_retracts
#print axioms CatLib.IsDominant.localModuleImage
#print axioms CatLib.IsDominant.localModuleImageForgetIso_monoidal
