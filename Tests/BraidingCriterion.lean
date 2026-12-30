/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:46:29 +08:00
-/
import CatLib.FusionCategory.Deformation.BraidingCriterion
import CatLib.FusionCategory.Deformation.BraidingBaseChange

/-! # Fixed-associator ideal and extension criteria -/

open CatLib CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules
open CategoryTheory MvPolynomial

universe z

variable {I k K U : Type z} {M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] [Field k] [Field K] [Algebra k K]
    {N : Rules I M} (A : N.Recoupling k)

example : A.braidingIdeal.FG := A.braidingIdeal_fg

noncomputable example : BraidedCategory A.Space ≃ zeroLocus k A.braidingIdeal :=
  A.braidingPointEquiv k

example [IsAlgClosed k] : Nonempty (BraidedCategory A.Space) ↔ A.braidingIdeal ≠ ⊤ :=
  A.braiding_nonempty_iff_ne_top k

example [IsAlgClosed k] (b : BraidedCategory (A.map (algebraMap k K)).Space) :
    Nonempty (BraidedCategory A.Space) :=
  (A.braiding_extension_iff K).mp ⟨b⟩

example [Finite U] (P : Set (MvPolynomial (N.SymbolCoordinate U) k)) :
    N.symbolIdeal (MvPolynomial.map (algebraMap k K) '' P) ≠ ⊤ ↔ N.symbolIdeal P ≠ ⊤ := by
  rw [← N.map_symbolIdeal]
  exact Affine.polynomial_map_ne_top_iff _ K

example (P : Set (MvPolynomial (N.SymbolCoordinate U) k))
    (q : N.SymbolAlgebra P →ₐ[k] K) :
    (N.symbolAlgebraEquiv P K q).recoupling =
      N.associatorAlgebraEquiv k K (q.comp (N.associatorToSymbols P)) :=
  N.symbolAlgebraEquiv_recoupling P K q

#print axioms Affine.polynomial_map_ne_top_iff
#print axioms Affine.polynomial_zeroLocus_nonempty_extension_iff
#print axioms symbolAlgebraEquiv_recoupling
#print axioms fiber_ne_top_iff
#print axioms Recoupling.braidingPointEquiv
#print axioms Recoupling.braiding_nonempty_iff_ne_top
#print axioms Recoupling.braiding_extension_iff
