/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:07:57 +08:00
-/
import CatLib.FusionCategory.DominantLocalImage
import CatLib.FusionCategory.Witt.GluingTransport

/-! # The right-adjoint comparison on local modules and their carriers -/

open CatLib CatLib.TensorFunctor CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
    {B : D} [MonObj B] (h : IsEtaleAlgebraObject B)

section
include a dom

example (X Y : D) : IsSplitEpi (Functor.LaxMonoidal.μ R X Y) :=
  splitEpi_tensorator_of_retracts a (dom.exists_retract k) X Y

example :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    ∃ (E : LinearBraidedEquivalence k (LocalModules B)
        (LocalModules (R.mapMon.obj (Mon.mk B)).X))
      (u : LocalModules.forget B ⋙ R ≅
        E.equiv.functor ⋙ LocalModules.forget (R.mapMon.obj (Mon.mk B)).X),
      u.hom.IsMonoidal ∧ ∀ M, (E.equiv.functor.obj M).obj.A = R.obj M.obj.A := by
  let := h.1
  let := (h.rightAdjoint (k := k) a).1
  exact ⟨dom.localModuleImage a h, dom.localModuleImageForgetIso a h,
    dom.localModuleImageForgetIso_monoidal a h, fun _ => rfl⟩

end

-- Both routes produce the same braided structure by proof irrelevance.
example {A : C} [MonObj A] [IsCommMonObj A] (sep : IsSeparableAlgebraObject A)
    [Limits.PreservesColimitsOfShape Limits.WalkingParallelPair F] :
    LocalModules.mapBraidedOfPreservesCoequalizers F A = LocalModules.mapBraided F sep :=
  rfl

#print axioms CatLib.TensorFunctor.splitEpi_tensorator_of_retracts
#print axioms CatLib.IsDominant.localModuleImage
#print axioms CatLib.IsDominant.localModuleImageForgetIso_monoidal
