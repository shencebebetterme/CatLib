/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassDuality

/-! # Finite simple decompositions with Schur's lemma

Outside abelian categories a decomposition into simples alone need not
imply that nonzero maps between simple objects are invertible.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

class HasSchurDecomposition (C : Type*) [Category* C] [HasZeroMorphisms C] : Prop
    extends HasSimpleBiproducts C where
  isIso_of_ne_zero : ∀ {X Y : C}, Simple X → Simple Y → ∀ {f : X ⟶ Y}, f ≠ 0 → IsIso f

theorem HasSchurDecomposition.ofAbelian {C : Type*} [Category* C] [Abelian C]
    (ss : ∀ X : C, IsFiniteSemisimple X) : HasSchurDecomposition C where
  decompose X := (hasSimpleBiproduct_iff X).mpr (ss X)
  isIso_of_ne_zero := by
    intro X Y hX hY f h
    exact isIso_of_hom_simple h

end CatLib
