/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:44:02 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleSupport
public import CatLib.CategoryTheory.Semisimple.Projective
public import CatLib.CategoryTheory.Semisimple.SupportedObjects

/-! # Support in a semisimple category

For semisimple objects every simple subquotient is already a subobject.
A Serre subcategory defined by this support can use the intrinsic
finite semisimple structure on supported objects.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M]

/-- Subquotient support and subobject support coincide in a semisimple category. -/
theorem simpleSupportIn_eq (ss : ∀ Y : M, IsFiniteSemisimple Y) (S : Set (SimpleClass M)) :
    simpleSupportIn S = simpleSupport S := by
  funext X
  apply propext
  constructor
  · rintro h i ⟨f, hf⟩
    exact h i ⟨_, f, 𝟙 _, mono_of_nonzero_from_simple hf, inferInstance⟩
  · rintro h i ⟨Y, g, p, hg, hp⟩
    let := (ss Y).isSplitEpi p
    exact h i ⟨section_ p ≫ g, fun z => id_nonzero i.rep (by
      have : section_ p = 0 := (cancel_mono g).mp (by simpa using z)
      rw [← IsSplitEpi.id p, this, zero_comp])⟩

/-- The full Serre subcategory with a prescribed simple support inherits
finite semisimplicity, and its simple objects are simple in the ambient category. -/
theorem simpleSupport.of_eq (k : Type*) [Field k] [Linear k M] [FiniteAbelianCategory k M]
    (ss : ∀ Y : M, IsFiniteSemisimple Y) {S : Set (SimpleClass M)}
    {P : ObjectProperty M} [P.IsSerreClass] (e : P = simpleSupport S) :
    FiniteAbelianCategory k P.FullSubcategory ∧ (∀ x : P.FullSubcategory, IsFiniteSemisimple x) ∧
    ∀ x : P.FullSubcategory, [Simple x] → Simple x.obj := by
  subst P
  let (i : SimpleClass M) : Projective i.rep := projective_of_semisimple ss _
  exact ⟨simpleSupport.finiteAbelian S k ss, simpleSupport.semisimple S ss,
    simpleSupport.simple_underlying S⟩

end CatLib
