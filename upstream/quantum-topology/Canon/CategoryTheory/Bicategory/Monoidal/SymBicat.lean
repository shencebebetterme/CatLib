/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The bundled notion of a symmetric monoidal bicategory, with auxiliary constructions.
-/
public import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section
/-! # Bundled symmetric monoidal bicategories -/

universe w v u w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {M''' : Type u₄} [Bicategory.{w₄, v₄} M''']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {S''' : TensorAssociator M'''} {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S} {U' : TensorUnit S'}
  {U'' : TensorUnit S''} {U''' : TensorUnit S'''} {ν : TwoUnitors U} {ν' : TwoUnitors U'}

/-- A *symmetric monoidal bicategory*, bundled with its carrier, the constituents of the monoidal
structure being separate fields: the tensor with its associator, the pentagonator with the
associahedron axiom, the unit with the unitors, the 2-unitors with the two unit axioms (SM2.i) and
(SM2.ii), and the braiding, hexagonators and symmetric syllepsis over them. The same notion as
`SymMonBicat`, which keeps the monoidal part as one `MonoidalBicategory`.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.308
Convention: the unit axioms imposed are (SM2.i) and (SM2.ii), the other two being redundant as p.301 notes; the right unitor is `A ⊗ I → A`, as in the appendix. -/
structure SymmetricMonoidalBicat where
  /-- The type of objects. -/
  carrier : Type u
  [bicategory : Bicategory.{w, v} carrier]
  /-- The tensor product with its associator. -/
  tensor : TensorAssociator carrier
  /-- The pentagonator. -/
  pentagonator : Pentagonator tensor
  /-- The associahedron axiom (SM1). -/
  associahedron : pentagonator.Associahedron
  /-- The unit with the two unitors. -/
  unit : TensorUnit tensor
  /-- The 2-unitors `λ`, `μ`, `ρ` with the two unit axioms (SM2.i) and (SM2.ii), which tie them to
  the pentagonator. -/
  coherentUnitors :
    {ν : TwoUnitors unit // ν.UnitPrism₂ pentagonator ∧ ν.UnitPrism₃ pentagonator}
  /-- The braiding, the hexagonators and the syllepsis, with their axioms. -/
  str : SymmetricMonoidalBicategory tensor pentagonator associahedron unit coherentUnitors.1

attribute [instance] SymmetricMonoidalBicat.bicategory

namespace SymmetricMonoidalBicat

/-- The 2-unitors `λ`, `μ`, `ρ` of a symmetric monoidal bicategory. -/
abbrev unitors (M : SymmetricMonoidalBicat.{w, v, u}) : TwoUnitors M.unit :=
  M.coherentUnitors.1

end SymmetricMonoidalBicat

end CategoryTheory.Bicategory
