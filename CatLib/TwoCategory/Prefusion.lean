/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:13:22 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TwoCategory.Fusion

/-! # Finite presemisimple and prefusion 2-categories

Douglas–Reutter, Definitions 1.2.7–8 and 2.1.6. Every object has a finite
simple decomposition. The sum of an arbitrary finite family need not exist.
The conditions on the local categories and on simple representatives are
the same as for CatLib's finite semisimple bicategories.
-/

@[expose] public section
namespace CategoryTheory.Bicategory.TensorActions
open CatLib.TwoCategory (SimpleObject)
variable {B : Type*} [Bicategory B] [Bicategory.Strict B]

/-- The object `A'` is a *right dual* of the object `A` of a semistrict monoidal 2-category,
or equivalently `A` is a *left dual* of `A'`: there are a counit 1-morphism `e : A ⊗ A' ⟶ I`,
a unit 1-morphism `i : I ⟶ A' ⊗ A`, an invertible 2-morphism from the composite
`(e ⊗ A) ∘ (A ⊗ i)` to the identity of `A`, and an invertible 2-morphism from the identity of
`A'` to the composite `(A' ⊗ e) ∘ (i ⊗ A')`.  The composites are formed along the equalities
`A ⊗ I = A = I ⊗ A` and `(A ⊗ A') ⊗ A = A ⊗ (A' ⊗ A)` of objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
See more: bdsv-modular-categories-bordism p.61 -/
def IsRightDual (M : TensorActions B) (A A' : B) : Prop :=
  ∃ (e : M.tensorObj A A' ⟶ M.tensorUnit) (i : M.tensorUnit ⟶ M.tensorObj A' A),
    Nonempty (eqToHom (M.tensorObj_unit_right A).symm ≫ (M.tensorLeft A).obj i ≫
        eqToHom (M.tensorObj_assoc A A' A).symm ≫ (M.tensorRight A).obj e ≫
        eqToHom (M.tensorObj_unit_left A) ≅ 𝟙 A) ∧
      Nonempty (𝟙 A' ≅ eqToHom (M.tensorObj_unit_left A').symm ≫ (M.tensorRight A').obj i ≫
        eqToHom (M.tensorObj_assoc A' A A') ≫ (M.tensorLeft A').obj e ≫
        eqToHom (M.tensorObj_unit_right A'))

variable (k : Type*) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A *prefusion 2-category* over a field `k`: a semistrict monoidal 2-category `M` on a linear
2-category over `k` (its spaces of 2-morphisms are finite-dimensional and composition with a
1-morphism is linear on them) which is finite presemisimple, with linear tensor products
`A ⊗ -` and `- ⊗ A`, in which every object has a right dual and a left dual and the unit object
is simple.  Finite presemisimple means: presemisimple, every category of 1-morphisms is finite
semisimple, and the simple objects fall into finitely many classes under equivalence.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37 -/
structure IsPrefusion (M : TensorActions B) : Prop where
  finite : CatLib.TwoCategory.FinitePresemisimple k B
  linear : M.IsLinear k
  exists_isRightDual (A : B) : ∃ A' : B, M.IsRightDual A A'
  exists_isLeftDual (A : B) : ∃ A' : B, M.IsRightDual A' A
  simple : SimpleObject M.tensorUnit

end CategoryTheory.Bicategory.TensorActions

namespace CatLib.TwoCategory
open CategoryTheory

variable {k : Type*} [Field k] {B : Type*} [Bicategory B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

namespace Gray
variable [Bicategory.Strict B]

/-- A finite presemisimple Gray monoid with linear tensor, object duals,
and a simple tensor unit. -/
abbrev IsPrefusion (k : Type*) [Field k] {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    (G : MonoidStructure B) : Prop := G.actions.IsPrefusion k

variable {G : MonoidStructure B}

omit [∀ X Y : B, Abelian (X ⟶ Y)] in
/-- Forgetting the choice of the cusps gives exactly the two triangle conditions. -/
theorem MonoidStructure.isRightDual_iff {X Y : B} :
    G.actions.IsRightDual X Y ↔ Nonempty (G.DualPair X Y) := by
  constructor
  · rintro ⟨e, i, ⟨a⟩, ⟨b⟩⟩
    exact ⟨⟨e, i, a, b⟩⟩
  · rintro ⟨d⟩
    exact ⟨d.ev, d.coev, ⟨d.zigIso⟩, ⟨d.zagIso⟩⟩

/-- The tensor unit of the original cubical monoid is simple. -/
theorem IsPrefusion.simple (h : IsPrefusion k G) : SimpleObject G.unit :=
  Bicategory.TensorActions.IsPrefusion.simple h

/-- Supply the object duals in the cubical presentation. -/
theorem IsPrefusion.ofDuals (finite : FinitePresemisimple k B)
    (linear : TensorLinear k G) (dual : G.HasDuals) (simple : SimpleObject G.unit) :
    IsPrefusion k G where
  finite := finite
  linear := linear
  exists_isRightDual X := (exists_congr fun _ => MonoidStructure.isRightDual_iff).mpr (dual.right X)
  exists_isLeftDual X := (exists_congr fun _ => MonoidStructure.isRightDual_iff).mpr (dual.left X)
  simple := simple

theorem IsPrefusion.rigid (h : IsPrefusion k G) : G.HasDuals where
  right X := (exists_congr fun _ => MonoidStructure.isRightDual_iff).mp (h.exists_isRightDual X)
  left X := (exists_congr fun _ => MonoidStructure.isRightDual_iff).mp (h.exists_isLeftDual X)

/-- Forget closure under sums and condensation splittings. -/
theorem IsFusion.prefusion (h : IsFusion k G) : IsPrefusion k G :=
  IsPrefusion.ofDuals h.finite.toFinitePresemisimple h.linear h.rigid h.simple

/-- Adding Cauchy completeness gives a fusion 2-category. -/
theorem IsPrefusion.fusion (h : IsPrefusion k G) (c : CauchyComplete B) : IsFusion k G :=
  ⟨⟨{ h.finite with complete := c }, h.linear, h.rigid⟩, h.simple⟩

end Gray

end CatLib.TwoCategory
