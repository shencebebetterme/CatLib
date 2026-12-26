/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The clauses of a presemisimple 2-category, in terms of the classes for bicategories.
-/
public import CatLib.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
public import CatLib.CategoryTheory.Linear.FiniteSemisimple
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ZeroObject

@[expose] public section
/-! # The clauses of a presemisimple 2-category -/

universe w' w v u

namespace CategoryTheory

open Limits

namespace Linear

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The simple objects of a finite semisimple category fall into finitely many isomorphism
classes. -/
theorem IsFiniteSemisimple.finite_simpleClasses (h : IsFiniteSemisimple k C) :
    Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out} := by
  obtain ⟨-, -, s, hs⟩ := h
  have hex : ∀ x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out},
      ∃ S : s, Nonempty (x.1.out ≅ S.1) := fun x =>
    let ⟨S, hS, hi⟩ := hs x.1.out x.2
    ⟨⟨S, hS⟩, hi⟩
  choose F hF using hex
  refine Finite.of_injective F fun x y hxy => ?_
  obtain ⟨ex⟩ := hF x
  obtain ⟨ey⟩ := hF y
  refine Subtype.ext ?_
  rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
  exact Quotient.sound ⟨ex ≪≫ eqToIso (congrArg Subtype.val hxy) ≪≫ ey.symm⟩

/-- A semisimple category with finite-dimensional spaces of morphisms and finitely many
isomorphism classes of simple objects is finite semisimple. -/
theorem IsFiniteSemisimple.mk_of_finite_simpleClasses (hss : IsSemisimpleCategory C)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hcl : Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out}) :
    IsFiniteSemisimple k C := by
  classical
  have := Fintype.ofFinite {x : Quotient (isIsomorphicSetoid C) // Simple x.out}
  refine ⟨hss, hfin, Finset.univ.image
    fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} => x.1.out, fun T hT => ?_⟩
  obtain ⟨e⟩ : Nonempty ((⟦T⟧ : Quotient (isIsomorphicSetoid C)).out ≅ T) :=
    Quotient.mk_out (s := isIsomorphicSetoid C) T
  exact ⟨_, Finset.mem_image.2 ⟨⟨⟦T⟧, Simple.of_iso e⟩, Finset.mem_univ _, rfl⟩, ⟨e.symm⟩⟩

end Linear

namespace Bicategory

variable {k : Type w'} [Field k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- A presemisimple 2-category is a locally semisimple bicategory. -/
theorem Presemisimple.isLocallySemisimple (h : Presemisimple k B) : IsLocallySemisimple B :=
  { homBiproducts := fun a b => (h.1 a b).toHasFiniteBiproducts
    whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
    add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
    isSemisimpleCategory := h.1 }

/-- Every 1-morphism of a presemisimple 2-category has a right adjoint. -/
theorem Presemisimple.isLeftAdjoint (h : Presemisimple k B) {a b : B} (f : a ⟶ b) :
    IsLeftAdjoint f :=
  let ⟨_, ⟨adj⟩⟩ := (h.2.1 f).1
  IsLeftAdjoint.mk adj

/-- A simple object of a bicategory with linear structure over `k` and pointed categories of
1-morphisms is a simple object of the linear 2-category. -/
theorem IsSimple.isSimpleObject [LocallyPointed B] {X : B} (hX : IsSimple X) :
    IsSimpleObject k X :=
  ⟨hX.1, fun A f hf => (hX.2 A f hf).imp id (isEquivalence_iff_exists_equivalence f).2⟩

/-- A simple object of a linear 2-category is a simple object of the bicategory. -/
theorem IsSimpleObject.isSimple [LocallyPointed B] {X : B} (hX : IsSimpleObject k X) :
    IsSimple X :=
  ⟨hX.1, fun A f hf => (hX.2 A f hf).imp id (isEquivalence_iff_exists_equivalence f).1⟩

/-- The identity 1-morphism of a simple object of a presemisimple 2-category is simple. -/
theorem Presemisimple.simple_id_of_isSimple (h : Presemisimple k B) {X : B} (hX : IsSimple X) :
    Simple (𝟙 X) :=
  haveI := h.1.locallyPointed
  (h.2.2.2 X hX.isSimpleObject).2.2

end Bicategory

end CategoryTheory
