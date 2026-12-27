/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
public import CatLib.CategoryTheory.Semisimple.TensorClass
public import CatLib.TensorCategory.SimpleClassDuality
/-
Graded vector spaces in the matrix model: the classes of simple objects, and morphisms from
the unit object to direct sums of tensor products of one-dimensional objects.
-/
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.Models.GradedVec.Scalar.Fusion

@[expose] public section
open CatLib
/-! # The simple objects of `Vec_G^ω` up to isomorphism -/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace CatLib.TensorCategory

namespace VecG

section Classes

variable (k : Type u) [Field k] {G : Type v} [Group G]
  (ω : CatLib.associatorCocycles G kˣ)

/-- The isomorphism classes of simple objects of `Vec_G^ω` are the elements of the group:
`g` corresponds to the class of the one-dimensional object of degree `g`. -/
noncomputable def simpleClassEquiv : G ≃ SimpleClass (VecG k ω) :=
  Equiv.ofBijective (fun g => SimpleClass.of (single k ω g)) (by
    constructor
    · intro g h hgh
      exact single_iso_iff.mp ((SimpleClass.of_eq_iff).mp hgh)
    · intro a
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple a.rep
      exact ⟨a.rep.deg i, ((SimpleClass.of_eq_iff).mpr ⟨asIso (incl a.rep i)⟩).trans
        (SimpleClass.of_rep a)⟩)

theorem simpleClassEquiv_apply (g : G) :
    simpleClassEquiv k ω g = SimpleClass.of (single k ω g) := rfl

/-- The chosen representative of the class of `g` is isomorphic to the one-dimensional
object of degree `g`. -/
theorem nonempty_out_simpleClassEquiv_iso (g : G) :
    Nonempty ((simpleClassEquiv k ω g).rep ≅ single k ω g) :=
  SimpleClass.rep_iso (single k ω g)

/-- For a finite group there are finitely many classes of simple objects. -/
instance finite_simpleClass [Finite G] : Finite (SimpleClass (VecG k ω)) :=
  Finite.of_equiv G (simpleClassEquiv k ω)

/-- Infinite grading groups give infinitely many simple classes. -/
theorem infinite_simpleClass [Infinite G] : Infinite (SimpleClass (VecG k ω)) :=
  Infinite.of_injective _ (simpleClassEquiv k ω).injective

/-- The rank of `Vec_G^ω` is the order of `G`. -/
theorem rank_eq : simpleRank (VecG k ω) = Nat.card G :=
  (Nat.card_congr (simpleClassEquiv k ω)).symm

end Classes

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : CatLib.associatorCocycles G kˣ}

/-- The tensor product of the one-dimensional objects of degrees `g` and `h` is the
one-dimensional object of degree `g * h`. -/
def singleTensorIso (g h : G) : single k ω g ⊗ single k ω h ≅ single k ω (g * h) :=
  monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1

theorem nonempty_single_tensor_single_iso (g h : G) :
    Nonempty (single k ω g ⊗ single k ω h ≅ single k ω (g * h)) :=
  ⟨singleTensorIso g h⟩

/-- The unit object is the one-dimensional object of degree `1`. -/
theorem nonempty_unit_iso_single : Nonempty (𝟙_ (VecG k ω) ≅ single k ω 1) :=
  ⟨Iso.refl _⟩

variable [Finite G]

end VecG

end CatLib.TensorCategory
