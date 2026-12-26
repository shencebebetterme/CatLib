/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Epimorphisms of semisimple categories split.
-/
public import Canon.Lemmas.Semisimple.Projective
public import Canon.TensorCat.Basic

@[expose] public section
/-!
# Epimorphisms of semisimple categories split

Every object of a semisimple abelian category is projective, so every epimorphism has a
section.

* `TensorCat.IsSemisimple.isSplitEpi_of_epi`: the statement in an abelian category.
* `TensorCat.IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite`: the same in a locally finite
  linear category, whose abelian structure is part of the hypothesis.
-/

open CategoryTheory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C]

/-- Every epimorphism of a semisimple abelian category splits. -/
theorem IsSemisimple.isSplitEpi_of_epi [Abelian C] [IsSemisimple C] {X Y : C} (f : X ⟶ Y)
    [Epi f] : IsSplitEpi f := by
  obtain ⟨s, hs⟩ := CategoryTheory.Semisimple.exists_section_of_epi
    (fun X : C => IsSemisimple.isSemisimpleObject X) f
  exact IsSplitEpi.mk' ⟨s, hs⟩

/-- Every epimorphism of a semisimple locally finite linear category splits. -/
theorem IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite (k : Type w) [Field k]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] {X Y : C} (f : X ⟶ Y)
    [Epi f] : IsSplitEpi f := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact IsSemisimple.isSplitEpi_of_epi f

end TensorCat
