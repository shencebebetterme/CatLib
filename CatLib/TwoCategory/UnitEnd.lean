/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.RegularGenerators
/-
The endomorphisms of the unit of a fusion 2-category form a fusion category.
-/
public import CatLib.CategoryTheory.Bicategory.HomModule.Action

@[expose] public section
open CatLib
/-! # Endomorphisms of an object with simple identity -/

universe w w' v u

open CategoryTheory CategoryTheory.Limits Bicategory

namespace CatLib.TwoCategory

variable {B : Type u} [Bicategory.{w', v} B]

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]

/-- The category of 1-endomorphisms of an object is multifusion when it is finite semisimple and
they all have adjoints. -/
theorem isMultifusion_end {a : B} (h : Linear.IsFiniteSemisimple k (a ⟶ a))
    (hadj : ∀ f : a ⟶ a, HasBothAdjoints f) : CatLib.AdmitsMultifusion k (EndMonoidal a) := by
  have := h.admitsFiniteAbelian
  exact (AdmitsLocallyFinite.multitensor (k := k) (C := EndMonoidal a) inferInstance
    ⟨endRigidOfAdjoints a hadj⟩ (endPreadditive a) (endLinear k a)).multifusion
    h.finite_simpleClasses h.toHasSimpleBiproducts

end CatLib.TwoCategory
