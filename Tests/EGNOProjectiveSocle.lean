/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:55:17 +08:00
-/
import CatLib.TensorCategory.ProjectiveSocle

/-! EGNO 6.1.5. Every indecomposable projective has a unique simple subobject. -/

open CategoryTheory CatLib

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    (P : C) [Projective P]

example (h : Indecomposable P) : ∃! S : Subobject P, Simple (S : C) :=
  existsUnique_simple_subobject_of_projective (LocallyFinite.finite_length (k := k) P) h

example (h : Indecomposable P) : ∃ S : Subobject P, IsSocle S ∧ Simple (S : C) :=
  simple_socle_of_projective (LocallyFinite.finite_length (k := k) P) h

#print axioms CatLib.HasFiniteLength.simple_subobject_le
#print axioms CatLib.HasFiniteLength.existsUnique_simple_subobject
#print axioms CatLib.HasFiniteLength.simple_socle_of_injective
#print axioms CatLib.simple_socle_of_projective
#print axioms CatLib.existsUnique_simple_subobject_of_projective
