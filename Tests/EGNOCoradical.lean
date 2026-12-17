/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:57:12 +08:00
-/
import CatLib.CategoryTheory.Abelian.Coradical

/-! EGNO 1.13.5 in the locally finite setting and for ordinary length categories. -/

open CatLib CategoryTheory

variable {C : Type*} [Category* C] [Abelian C]

example (k : Type*) [Field k] [Linear k C] [LocallyFinite k C] :
    (∀ X : C, IsFiniteSemisimple X) ↔ coradicalFiltration C 0 = coradicalFiltration C 1 :=
  LocallyFinite.semisimple_iff_coradical_eq k C

example (finite : ∀ X : C, HasFiniteLength X) :
    (∀ X : C, IsFiniteSemisimple X) ↔ coradicalFiltration C 0 = coradicalFiltration C 1 :=
  semisimple_iff_coradical_eq finite

example (S : ShortComplex C) (hs : S.ShortExact) (hA : IsFiniteSemisimple S.X₁)
    [Simple S.X₃] (ns : ¬ IsSplitEpi S.g) :
    coradicalFiltration C 1 S.X₂ ∧ ¬ coradicalFiltration C 0 S.X₂ :=
  coradical_of_nonsplit_extension S hs hA ns

#print axioms CatLib.IsFiniteSemisimple.isSocle_mk
#print axioms CatLib.IsFiniteSemisimple.isSocle_top
#print axioms CatLib.IsFiniteSemisimple.isSocleLayer_one
#print axioms CatLib.IsFiniteSemisimple.mem_coradical_zero
#print axioms CatLib.IsSocleLayer.eq_top_of_mem_coradical_zero
#print axioms CatLib.coradical_of_nonsplit_extension
#print axioms CatLib.splitEpi_of_coradical_eq
#print axioms CatLib.HasFiniteLength.semisimple_of_coradical_eq
#print axioms CatLib.semisimple_iff_coradical_eq
#print axioms CatLib.LocallyFinite.semisimple_iff_coradical_eq
