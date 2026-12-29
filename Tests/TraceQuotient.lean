/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:20 +08:00
-/
import CatLib.CategoryTheory.Semisimple.TraceQuotient

open CategoryTheory CatLib
noncomputable section

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)

example : t.project.Linear k := inferInstance

-- No smallness assumption on the surviving indecomposables.
example [IsAlgClosed k] [LocallyFinite k C] : t.Label ≃ SimpleClass t.Quot := t.simpleEquiv

example [IsAlgClosed k] [LocallyFinite k C] (i : t.Label) :
    (t.simpleEquiv i).rep ≅ t.project.obj (t.rep i) :=
  t.simpleRepIso i

#print axioms CyclicTrace.simpleEquiv

example {X Y : C} (f : X ⟶ Y)
    (h : ∀ g : t.project.obj Y ⟶ t.project.obj X, t.descend.tr _ (t.project.map f ≫ g) = 0) :
    t.project.map f = 0 :=
  t.nondegenerate _ h

example [IsAlgClosed k] [LocallyFinite k C] {X Y : C} (dX : Indecomposable X)
    (dY : Indecomposable Y) (f : X ⟶ Y) :
    t.project.map f ≠ 0 ↔ t.tr Y (𝟙 Y) ≠ 0 ∧ IsIso f := by
  rw [ne_eq, t.map_zero_iff, t.mem_radical_iff dX (LocallyFinite.finite_length (k := k) Y) dY]
  simp only [not_or, not_not]

#print axioms CyclicTrace.mem_radical_iff_components
#print axioms CyclicTrace.trace_nilpotent
#print axioms CyclicTrace.mem_radical_iff
#print axioms CyclicTrace.descend
#print axioms CyclicTrace.nondegenerate
#print axioms CyclicTrace.simple_project
#print axioms CyclicTrace.isZero_project_iff
#print axioms CyclicTrace.project_iso_iff
