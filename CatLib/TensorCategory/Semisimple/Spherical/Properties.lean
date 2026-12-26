/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.SemisimpleSpherical.
-/
module
public import CatLib.TensorCategory.AdditiveSpherical
public import CatLib.TensorCategory.Semisimple.Spherical

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Semisimple spherical categories -/

universe w v u

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object `X` of a `k`-linear category is simple, in the sense used for spherical categories,
when the scalars are exactly its endomorphisms: the map `k → End X`, `a ↦ a • 𝟙 X`, is a
bijection.

See more: barrett-westbury-pl-invariants p.8
Convention: this is the condition `End X ≅ k` of the source, read as an isomorphism of `k`-algebras; it is not Mathlib's `CategoryTheory.Simple`, which asks that every nonzero monomorphism into `X` be an isomorphism. -/
def IsSimpleObject (X : C) : Prop :=
  Function.Bijective (algebraMap k (End X))

variable {J : Type*} (S : J → C)

open Classical in
/-- The map from the direct sum over `j` of the spaces `(X ⟶ S j) ⊗ (S j ⟶ Y)` to `X ⟶ Y` that
composes the two factors of each summand, for a family `S` of objects. -/
noncomputable def compositionSum (X Y : C) :
    (DirectSum J fun j => (X ⟶ S j) ⊗[k] (S j ⟶ Y)) →ₗ[k] (X ⟶ Y) :=
  DirectSum.toModule k J (X ⟶ Y) fun j => TensorProduct.lift (Linear.comp X (S j) Y)

/-- A family `S` of objects of a `k`-linear category splits the category when its members are
non-zero (their endomorphism rings are not the zero ring) and pairwise non-isomorphic and, for
all objects `X` and `Y`, composition is a bijection from the direct sum over `j` of the spaces
`(X ⟶ S j) ⊗ (S j ⟶ Y)` onto `X ⟶ Y`. -/
def IsSplittingFamily : Prop :=
  (∀ j, Nontrivial (End (S j))) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
    ∀ X Y : C, Function.Bijective (compositionSum k S X Y)

end Linear

section Spherical

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A semisimple spherical category over the field `k`: an additive spherical category that is
non-degenerate and has a set `J` of non-zero, pairwise non-isomorphic objects that splits it:
for all objects `X` and `Y`, composition is a bijection from the direct sum over `a ∈ J` of the
spaces `(X ⟶ a) ⊗ (a ⟶ Y)` onto `X ⟶ Y`.  Neither direct sums nor kernels are required to exist.

See more: barrett-westbury-pl-invariants p.8 -/
def IsSemisimpleSpherical : Prop :=
  IsAdditiveSpherical k C ∧ IsNonDegenerate C ∧
    ∃ J : Set C, IsSplittingFamily k fun a : J => (a : C)

/-- A semisimple spherical category is finite when its simple objects fall into finitely many
isomorphism classes.

See more: barrett-westbury-pl-invariants p.8 -/
def IsFiniteSemisimpleSpherical : Prop :=
  IsSemisimpleSpherical k C ∧
    (Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X}).Finite

end Spherical

namespace IsAdditiveSpherical

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalStructure C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [hC : IsAdditiveSpherical k C]

open Classical in
/-- The dimension of an additive spherical category over `k`, a scalar or `∞`, written `⊤`: the sum,
over the isomorphism classes of simple objects, of the square of the dimension of an object of the
class, and `∞` if infinitely many of these squares are not zero.  In a semisimple spherical category
none of them is zero, so that the dimension is `∞` exactly when there are infinitely many simple
objects up to isomorphism, as Müger defines it.  The dimension of an object is an endomorphism of
the unit object; it is read as an element of `k` through the bijection `k → End (𝟙_ C)`. -/
noncomputable def extendedDim : WithTop k :=
  let d (c : Quotient (isIsomorphicSetoid C)) : k :=
    (RingEquiv.ofBijective (algebraMap k (End (𝟙_ C))) hC.algebraMap_bijective).symm
      (End.of (ChosenPivotal.rightDim (Quotient.out c))) ^ 2
  if h : (Quotient.mk (isIsomorphicSetoid C) '' {X : C | IsSimpleObject k X} ∩
      Function.support d).Finite then
    ((∑ c ∈ h.toFinset, d c : k) : WithTop k)
  else ⊤

/-- The dimension `K` of a finite semisimple spherical category over `k`: the sum, over the
isomorphism classes of simple objects, of the square of the dimension of an object of the class.
It is the value in `k` of `extendedDim`.

See more: barrett-westbury-pl-invariants p.8
Convention: as in Definition 2.13 the notion is for finite semisimple spherical categories; with infinitely many simple objects `extendedDim` is Müger's `∞`, for which the default `0` stands here; outside semisimple ones a sum of finitely many non-zero squares, else `0`; `Quotient.out` is harmless. -/
noncomputable def categoryDim : k :=
  (extendedDim k C).untopD 0

end IsAdditiveSpherical

end CategoryTheory
