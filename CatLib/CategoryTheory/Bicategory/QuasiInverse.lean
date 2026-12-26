/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A homomorphism of bicategories with an inverse up to pseudonatural equivalence is a biequivalence.
-/
public import CatLib.CategoryTheory.Bicategory.Biequivalence

@[expose] public section
/-! # Homomorphisms with an inverse up to pseudonatural equivalence -/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory

namespace Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Precomposition with an equivalence 1-cell `e : a ≌ b` is an equivalence of categories
`(b ⟶ c) ≌ (a ⟶ c)`. -/
def Equivalence.precompEquivalence {a b : B} (e : a ≌ b) (c : B) : (b ⟶ c) ≌ (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (precomp c e.hom) (precomp c e.inv)
    ((leftUnitorNatIso b c).symm ≪≫ (precomposing b b c).mapIso e.counit.symm ≪≫
      associatorNatIsoRight e.inv e.hom c)
    ((associatorNatIsoRight e.hom e.inv c).symm ≪≫ (precomposing a a c).mapIso e.unit.symm ≪≫
      leftUnitorNatIso a c)

/-- Postcomposition with an equivalence 1-cell `e : b ≌ c` is an equivalence of categories
`(a ⟶ b) ≌ (a ⟶ c)`. -/
def Equivalence.postcompEquivalence {b c : B} (e : b ≌ c) (a : B) : (a ⟶ b) ≌ (a ⟶ c) :=
  CategoryTheory.Equivalence.mk (postcomp a e.hom) (postcomp a e.inv)
    ((rightUnitorNatIso a b).symm ≪≫ (postcomposing a b b).mapIso e.unit ≪≫
      (associatorNatIsoLeft a e.hom e.inv).symm)
    (associatorNatIsoLeft a e.inv e.hom ≪≫ (postcomposing a c c).mapIso e.counit ≪≫
      rightUnitorNatIso a c)

end Bicategory

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

end Pseudofunctor

end CategoryTheory
