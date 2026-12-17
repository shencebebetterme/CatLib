/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:45:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Yoneda

/-! # Introduction (pp. 1–8)

The common example is the braid relation on three consecutive labels. In the tensor
category it follows from the hexagons. In a field theory it comes from isotopy of
tangles, and in a modular functor from isotopy of homeomorphisms or homotopy of
paths in moduli space. The local scan skips printed p. 2. The outline on pp. 1–2
was cross-checked against the [authors' preliminary introduction](https://www.math.stonybrook.edu/~kirillov/tensor/tensor.html).
-/

namespace books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors

open CategoryTheory CategoryTheory.MonoidalCategory

section Introduction

-- pp. 1–2. A braiding exchanges two tensor factors by a natural isomorphism.
-- A TQFT sends a cobordism to a linear map and a closed 3-manifold to a scalar.
-- A modular functor assigns state spaces to labeled surfaces and identifies the
-- state space of a sewn surface by factorization along the seam.
#check BraidedCategory.braiding

-- p. 3, QYBE. Read f ≫ g as the book's g ∘ f. Retaining all associators lets the
-- two three-crossing paths have literally the same source and target in Lean.
#check BraidedCategory.yang_baxter_iso

-- pp. 3–5, Figs. 0.1–0.4. For a labeled sphere, apply Hom(𝟙, –) to the braid
-- relation. The state f is carried to the same outgoing state along either word.
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

example (X Y Z : C) (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    f ≫ (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      f ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
        (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom :=
  congrArg (f ≫ ·) (BraidedCategory.yang_baxter X Y Z)
end

-- p. 5. For an arbitrary number of incoming labels the comparison identifies
-- the sphere state space with Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ). Postcomposition is the
-- action of this representable functor on morphisms.
#check coyoneda

/-! ### The correspondences (pp. 5–8)

* Theorem 4.4.3 constructs a three-dimensional theory from a modular category with
  equal Gauss sums `p⁺ = p⁻`. Its restriction to surfaces gives a modular functor.
  In the reverse direction §5.8 uses Heegaard splittings to obtain closed-manifold
  invariants and an unextended theory on cobordisms. The construction with full
  category markings is left open in this edition.
* Chapter 5 reconstructs tensor products from genus-zero sewing. Weak rigidity
  is automatic in the reconstruction. The upgrade to a modular category in
  Theorem 5.5.1 requires rigidity, and the central extension is treated in §5.7.
* Theorem 6.4.2 identifies topological and complex-analytic modular functors
  through regular-singular monodromy compatible with gluing. Chapter 7 constructs
  the WZW example from affine Lie algebra coinvariants.
-/

end Introduction

end books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors
