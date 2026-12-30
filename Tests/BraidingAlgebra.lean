/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:37:12 +08:00
-/
import CatLib.FusionCategory.Deformation.BraidingPoints

/-! # Tests for simultaneous associator and braiding coordinates -/

open CatLib CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules MvPolynomial

universe z

variable {I k K U : Type z} {M : Type}
    [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] [Field K] [Algebra k K] (N : Rules I M)
    (P : Set (MvPolynomial (N.SymbolCoordinate U) k))

example {R : Type z} [CommRing R] [Finite U]
    (Q : Set (MvPolynomial (N.SymbolCoordinate U) R)) (h : Q.Finite) :
    Algebra.FinitePresentation R (N.SymbolAlgebra Q) :=
  N.symbolAlgebra_finitePresentation Q h

noncomputable example : (N.SymbolAlgebra P →ₐ[k] K) ≃ N.SymbolSolution P K :=
  N.symbolAlgebraEquiv P K

example :
    (zeroLocus K (N.symbolIdeal P)).Nonempty ↔
      ∃ (A : N.Recoupling K) (B : BraidingSymbols A) (x : U → K),
        ∀ p ∈ P, aeval (N.symbolPoint A B x) p = 0 :=
  N.symbolZeroLocus_extension_iff P K

example (s : N.SymbolSolution P k) (a b c : I) (i : N.Slot a b c) (j : N.Slot b a c) :
    (s.map (Algebra.ofId k K)).braiding.R a b c i j =
      algebraMap k K (s.braiding.R a b c i j) :=
  s.crossing_map (Algebra.ofId k K) a b c i j

-- A single additional equation ties an auxiliary variable to an actual crossing entry.
example [Finite U] [IsAlgClosed k] (u : U) (a b c : I)
    (i : N.Slot a b c) (j : N.Slot b a c) :
    N.symbolIdeal ({X (N.extraCoord u) - X (N.rCoord a b c i j)} :
      Set (MvPolynomial (N.SymbolCoordinate U) k)) ≠ ⊤ ↔
    ∃ (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k), x u = B.R a b c i j := by
  rw [N.symbolIdeal_ne_top_iff]
  simp only [Set.forall_mem_singleton, map_sub, aeval_X, symbolPoint_extraCoord,
    symbolPoint_rCoord, sub_eq_zero]

#print axioms CatLib.Affine.proper_iff_of_point_surjective
#print axioms CatLib.Affine.quotientPointEquiv
#print axioms symbolAlgebra_finitePresentation
#print axioms symbolZeroLocus_extension_iff
#print axioms symbolIdeal_ne_top_iff
#print axioms symbolAlgebraEquiv
#print axioms symbolAlgebraEquiv_comp
#print axioms SymbolSolution.map_comp
