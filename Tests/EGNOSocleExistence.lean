/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:32:33 +08:00
-/
import CatLib.CategoryTheory.Abelian.SocleExistence

open CategoryTheory CatLib

variable {C : Type*} [Category* C] [Abelian C]

example {X : C} (finite : HasFiniteLength X) :
    ∃ S : Subobject X, IsSocle S ∧ IsFiniteSemisimple (S : C) :=
  finite.exists_semisimple_socle

example {X : C} (finite : HasFiniteLength X) : IsNoetherianObject X :=
  finite.isNoetherianObject

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
include k

example (X : C) : ∃ S : Subobject X, IsSocle S ∧ IsFiniteSemisimple (S : C) :=
  exists_semisimple_socle k X

example {X : C} {S : Subobject X} (h : IsSocle S) : IsFiniteSemisimple (S : C) :=
  h.semisimple k

example (X : C) (n : ℕ) : ∃! S : Subobject X, IsSocleLayer X n S := by
  obtain ⟨S, h⟩ := IsSocleLayer.exists_layer k X n
  exact ⟨S, h, fun _ h' => h'.unique h⟩

#print axioms HasFiniteLength.isNoetherianObject
#print axioms HasFiniteLength.semisimple_sup
#print axioms HasFiniteLength.exists_greatest_semisimple
#print axioms HasFiniteLength.exists_semisimple_socle
#print axioms exists_semisimple_socle
#print axioms IsSocle.semisimple
#print axioms IsSocleLayer.exists_layer
