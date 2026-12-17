/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:13:22 +08:00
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
namespace CatLib.TwoCategory
open CategoryTheory

/-- Finite local semisimplicity, adjoints, decomposition of each object
and a finite family meeting all equivalence classes of simple objects. -/
class FinitePresemisimple (k : Type*) [Field k] (B : Type*) [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)] : Prop
    extends LocallyFiniteSemisimple k B, HasAdjoints B where
  decomposition : HasSimpleDecompositions B
  finiteSimples : FiniteSimpleObjects B

variable {k : Type*} [Field k] {B : Type*} [Bicategory B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- Isolate Cauchy completeness from the local and finiteness properties. -/
theorem finiteSemisimple_iff :
    FiniteSemisimple k B ↔ FinitePresemisimple k B ∧ CauchyComplete B :=
  ⟨fun h => ⟨{ h with decomposition := h.decomposition, finiteSimples := h.finiteSimples },
    h.complete⟩, fun ⟨h,c⟩ => { h with complete := c }⟩

namespace Gray
variable [Bicategory.Strict B]

/-- A finite presemisimple Gray monoid with linear tensor, object duals,
and a simple tensor unit. -/
structure IsPrefusion (k : Type*) [Field k] {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    (G : MonoidStructure B) : Prop where
  finite : FinitePresemisimple k B
  linear : TensorLinear k G
  rigid : G.HasDuals
  simple : SimpleObject G.unit

variable {G : MonoidStructure B}

/-- Forget closure under sums and condensation splittings. -/
theorem IsFusion.prefusion (h : IsFusion k G) : IsPrefusion k G :=
  ⟨(finiteSemisimple_iff.mp h.finite).1, h.linear, h.rigid, h.simple⟩

/-- Adding Cauchy completeness gives a fusion 2-category. -/
theorem IsPrefusion.fusion (h : IsPrefusion k G) (c : CauchyComplete B) : IsFusion k G :=
  ⟨⟨finiteSemisimple_iff.mpr ⟨h.finite,c⟩, h.linear, h.rigid⟩, h.simple⟩

end Gray

/-- Finite semisimplicity supplies every presemisimple hypothesis,
without using the splitting or direct sum existence fields. -/
instance (priority := low) FiniteSemisimple.toFinitePresemisimple
    [h : FiniteSemisimple k B] : FinitePresemisimple k B :=
  (finiteSemisimple_iff.mp h).1

end CatLib.TwoCategory
