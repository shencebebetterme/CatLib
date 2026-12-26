/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: the classes of simple objects, and morphisms from
the unit object to direct sums of tensor products of one-dimensional objects.
-/
public import Canon.Lemmas.Semisimple.TensorClass
public import Canon.Lemmas.TensorCat.SimpleClass
public import Canon.Lemmas.TensorCat.VecG.Fusion
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-! # The simple objects of `Vec_G^ω` up to isomorphism -/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace TensorCat

namespace VecG

section Classes

variable (k : Type u) [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The isomorphism classes of simple objects of `Vec_G^ω` are the elements of the group:
`g` corresponds to the class of the one-dimensional object of degree `g`. -/
noncomputable def simpleClassEquiv : G ≃ SimpleClass (VecG k ω) :=
  Equiv.ofBijective (fun g => SimpleClass.mk (single k ω g)) (by
    constructor
    · intro g h hgh
      exact single_iso_iff.mp ((SimpleClass.mk_eq_mk_iff _ _).mp hgh)
    · intro a
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple a.out
      exact ⟨a.out.deg i, ((SimpleClass.mk_eq_mk_iff _ _).mpr ⟨asIso (incl a.out i)⟩).trans
        (SimpleClass.mk_out a)⟩)

/-- The chosen representative of the class of `g` is isomorphic to the one-dimensional
object of degree `g`. -/
theorem nonempty_out_simpleClassEquiv_iso (g : G) :
    Nonempty ((simpleClassEquiv k ω g).out ≅ single k ω g) :=
  SimpleClass.nonempty_out_mk_iso (single k ω g)

/-- For a finite group there are finitely many classes of simple objects. -/
instance finite_simpleClass [Finite G] : Finite (SimpleClass (VecG k ω)) :=
  Finite.of_equiv G (simpleClassEquiv k ω)

end Classes

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The tensor product of the one-dimensional objects of degrees `g` and `h` is the
one-dimensional object of degree `g * h`. -/
theorem nonempty_single_tensor_single_iso (g h : G) :
    Nonempty (single k ω g ⊗ single k ω h ≅ single k ω (g * h)) :=
  ⟨monoIso (X := single k ω g ⊗ single k ω h) (Y := single k ω (g * h))
    (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1⟩

/-- The unit object is the one-dimensional object of degree `1`. -/
theorem nonempty_unit_iso_single : Nonempty (𝟙_ (VecG k ω) ≅ single k ω 1) :=
  ⟨Iso.refl _⟩

variable [Finite G]

end VecG

end TensorCat
