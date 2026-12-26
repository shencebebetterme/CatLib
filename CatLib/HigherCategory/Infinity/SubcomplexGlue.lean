/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

@[expose] public section
/-! # Gluing and extending maps out of simplicial subsets -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

namespace InfinityCat

variable {X W : SSet.{u}}

/-- The map `Δ[a] ⊗ Δ[b] ⟶ Δ[c]` which applies a monotone map to the vertices of a simplex. -/
def mapOfPair {a b c : ℕ} (f : Fin (a + 1) × Fin (b + 1) →o Fin (c + 1)) :
    (Δ[a] ⊗ Δ[b] : SSet.{u}) ⟶ Δ[c] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (f.comp ((stdSimplex.objEquiv x.1).toOrderHom.prod (stdSimplex.objEquiv x.2).toOrderHom)))
  naturality _ _ _ := rfl

end InfinityCat
