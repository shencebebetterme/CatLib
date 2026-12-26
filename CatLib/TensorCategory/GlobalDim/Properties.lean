/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Squared norms of simple objects and the global dimension of a fusion category.
-/
public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.SimpleClassDuality
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
open CatLib
/-!
# Squared norms and the global dimension

Let `C` be a fusion category over `k` with right duals. No pivotal structure is assumed.

* `CatLib.TensorCategory.squaredNormOf k ψ`: for an isomorphism `ψ : X ≅ Xᘁᘁ` of a simple object with its
  double dual, the scalar `d₊ d₋`, the product of the two traces of the identity of `X` made
  with `ψ` and with `ψ⁻¹`.
* `CatLib.TensorCategory.squaredNorm k X`: the squared norm `|X|²` of a simple object, the scalar `d₊ d₋`
  common to all the isomorphisms `X ≅ Xᘁᘁ`.
* `CatLib.TensorCategory.globalDim k C`: the global (categorical) dimension of `C`, the sum of the squared
  norms of representatives of the isomorphism classes of simple objects.

The duals are Mathlib's right duals `Xᘁ`, which are the duals `X*` of Drinfeld, Gelaki,
Nikshych and Ostrik: the evaluation is `Xᘁ ⊗ X ⟶ 𝟙` and the coevaluation is `𝟙 ⟶ X ⊗ Xᘁ`.
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The scalar `d₊ d₋` of a simple object `X` of a fusion category, computed with an
isomorphism `ψ : X ≅ Xᘁᘁ`: `d₊` is the loop `𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` made of the
coevaluation of `X`, of `ψ` and of the evaluation of `Xᘁ`, and `d₋` is the loop
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` made of the coevaluation of `Xᘁ`, of `ψ⁻¹` and of the
evaluation of `X`.

See more: dgno-braided-fusion-i p.9
Convention: a loop, an endomorphism of the unit object, is read as the scalar `a` with loop `= a • 𝟙` by `CatLib.endScalar`; in a fusion category there is exactly one such `a`, so the default `0` of `CatLib.endScalar` is not used. -/
noncomputable def squaredNormOf [AdmitsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    k :=
  endScalar k (η_ X (Xᘁ : C) ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) *
    endScalar k (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv ≫ ε_ X (Xᘁ : C))

open Classical in
/-- The squared norm `|X|²` of a simple object `X` of a fusion category: the scalar `d₊ d₋` of
`CatLib.TensorCategory.squaredNormOf`, which over an algebraically closed field is the same for all the
isomorphisms `ψ : X ≅ Xᘁᘁ`.

See more: dgno-braided-fusion-i p.9
Convention: the value is the scalar that all isomorphisms of `X` with its double dual give, and `0` if there is no such isomorphism or if two of them give different scalars; neither happens over an algebraically closed field, the setting of the source. -/
noncomputable def squaredNorm [AdmitsFusion k C] (X : C) [Simple X] : k :=
  if h : ∃ c : k, Set.range (fun ψ : X ≅ ((Xᘁ : C)ᘁ : C) => squaredNormOf k ψ) = {c} then
    h.choose
  else 0

variable (C) in
open Classical in
/-- The global dimension (categorical dimension) of a fusion category `C` over `k`: the sum
over the isomorphism classes of simple objects of the squared norm of a representative.

See more: dgno-braided-fusion-i p.9
Convention: the value is `0` when `C` is not a fusion category over `k`; for a fusion category the sum is finite, and over an algebraically closed field every summand is the scalar `d₊ d₋` of any isomorphism of the representative with its double dual. -/
noncomputable def globalDim : k :=
  if _ : AdmitsFusion k C then ∑ᶠ a : SimpleClass C, squaredNorm k a.rep else 0

end CatLib.TensorCategory
