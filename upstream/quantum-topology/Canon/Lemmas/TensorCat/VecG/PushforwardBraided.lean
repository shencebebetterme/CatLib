/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: centralizers and the Müger centre for the braiding
of an abelian 3-cocycle, and the braided functor induced by a homomorphism of groups.
-/
public import Canon.Lemmas.AbelianCocycle.Basic
public import Canon.Lemmas.TensorCat.VecG.Braided
public import Canon.Lemmas.TensorCat.VecG.Fusion
public import Canon.TensorCat.Centralizer
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Monoidal.Functor

@[expose] public section
/-! # Centralizers in the braided category `Vec_G^(ω,c)` -/

universe u v v₁ v₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

section SelfBraiding

/-- The entry of the braiding at a pair of basis vectors and the exchanged pair. -/
theorem mat_braiding_hom_swap (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (i : X.ι)
    (j : Y.ι) : mat (β_ X Y).hom (i, j) (j, i) = (ζ.1.2 (X.deg i) (Y.deg j) : k) := by
  rw [mat_braiding_hom]
  exact ite_eq_left rfl

end SelfBraiding

end VecG

end TensorCat

/-! ## Change of group for the braided category `Vec_G^(ω,c)` -/

open CategoryTheory MonoidalCategory
