/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:57:22 +08:00
-/
import CatLib.FusionCategory.Grading.DeligneSolvable

open CategoryTheory CatLib CatLib.TensorCategory
attribute [local instance] AdmitsFusion.ofExisting
universe v

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [Preadditive E] [Linear k E] [MonoidalCategory E]
    {T : C × D ⥤ E} [T.Monoidal] (h : IsDeligneProduct k T)

example (c : IsSolvableFusion k C) (d : IsSolvableFusion k D) :
    letI := h.isFusion
    letI := (AdmitsMultitensor.hasDuals (k := k) (C := E)).some
    letI := AdmitsFusion.withDuals k E
    IsSolvableFusion k E := by
  let := h.isFusion
  let := (AdmitsMultitensor.hasDuals (k := k) (C := E)).some
  let := AdmitsFusion.withDuals k E
  exact h.solvable c d

#print axioms CatLib.TensorCategory.IsDeligneProduct.solvable
#print axioms CatLib.TensorCategory.IsDeligneProduct.weaklyGroupTheoretical
