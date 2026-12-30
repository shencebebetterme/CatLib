/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:16:31 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Transporting a square of left adjoints across equivalences

If the vertical edges are equivalences, a comparison of the horizontal
left adjoints gives an invertible comparison of their right adjoints.
-/

@[expose] public section
namespace CategoryTheory.Bicategory
variable {B : Type*} [Bicategory B] {A A' X X' : B}

/-- Conjugate the isomorphism between the composite left adjoints, then
cancel the inverses of the two vertical equivalences. -/
def Adjunction.rightIsoOfSquare {f : A ⟶ X} {r : X ⟶ A} {g : A' ⟶ X'} {s : X' ⟶ A'}
    (a : f ⊣ r) (b : g ⊣ s) (U : Equivalence A A') (V : Equivalence X X')
    (h : U.hom ≫ g ≅ f ≫ V.hom) : r ≫ U.hom ≅ V.hom ≫ s :=
  let w := conjugateIsoEquiv (a.comp V.adj) (U.adj.comp b) h
  (λ_ _).symm ≪≫ (V.unit ▷ᵢ (r ≫ U.hom)) ≪≫ (α_ _ _ _) ≪≫
    (V.hom ◁ᵢ ((α_ _ _ _).symm ≪≫ (w ▷ᵢ U.hom) ≪≫ (α_ _ _ _) ≪≫
      (s ◁ᵢ U.counit) ≪≫ (ρ_ _)))

end CategoryTheory.Bicategory
