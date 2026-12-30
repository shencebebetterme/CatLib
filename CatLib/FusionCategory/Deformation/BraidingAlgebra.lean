/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:29:43 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingEquations
public import CatLib.AlgebraicGeometry.PolynomialPoints
public import Mathlib.RingTheory.FinitePresentation

/-! # Coordinate algebra of simultaneous associators and braidings

Auxiliary variables and further polynomials can encode additional conditions.
The coordinate algebra uses the generated ideal itself. Its points over
any field extension retain the prescribed forward and inverse matrices.
-/

@[expose] public section
noncomputable section
universe z
open MvPolynomial

namespace CatLib.FusionMultiplicity.Rules

variable {I U R S k K : Type z} {M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] (N : Rules I M)

section Polynomials

variable [CommRing R] [CommRing S]

/-- Evaluate a coherence residual at the independent indeterminates. -/
def symbolPolynomial (R U : Type z) [CommRing R] (e : N.SymbolEquation) :
    MvPolynomial (N.SymbolCoordinate U) R :=
  N.symbolResidual X e

@[simp] theorem aeval_symbolPolynomial [Algebra R S]
    (v : N.SymbolCoordinate U → S) (e : N.SymbolEquation) :
    aeval v (N.symbolPolynomial R U e) = N.symbolResidual v e := by
  have h := N.map_symbolResidual (aeval (R := R) v).toRingHom X e
  have hv : (aeval (R := R) v).toRingHom ∘ X = v := by ext; simp
  rw [hv] at h
  exact h

variable (P : Set (MvPolynomial (N.SymbolCoordinate U) R))

/-- The joint coherence ideal, together with arbitrary additional equations. -/
def symbolIdeal : Ideal (MvPolynomial (N.SymbolCoordinate U) R) :=
  Ideal.span (Set.range (N.symbolPolynomial R U) ∪ P)

/-- The quotient representing simultaneous symbols with extra equations. -/
abbrev SymbolAlgebra := MvPolynomial (N.SymbolCoordinate U) R ⧸ N.symbolIdeal P

/-- A finite list of additional equations gives finite generation over every base ring. -/
theorem symbolIdeal_fg (h : P.Finite) : (N.symbolIdeal P).FG :=
  Submodule.fg_span ((Set.finite_range _).union h)

/-- With finitely many extra variables this is a finitely presented algebra. -/
theorem symbolAlgebra_finitePresentation [Finite U] (h : P.Finite) :
    Algebra.FinitePresentation R (N.SymbolAlgebra P) :=
  Algebra.FinitePresentation.quotient (N.symbolIdeal_fg P h)

end Polynomials

section Points

variable [Field k] (P : Set (MvPolynomial (N.SymbolCoordinate U) k))

theorem mem_symbolZeroLocus [Field K] [Algebra k K] (v : N.SymbolCoordinate U → K) :
    v ∈ zeroLocus K (N.symbolIdeal P) ↔
      (∀ e, N.symbolResidual v e = 0) ∧ ∀ p ∈ P, aeval v p = 0 := by
  rw [symbolIdeal, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_union, Set.forall_mem_range, aeval_symbolPolynomial]

/-- Over an arbitrary field extension the points are simultaneous solutions
of the original equations and the additional conditions. -/
theorem symbolZeroLocus_extension_iff (K : Type z) [Field K] [Algebra k K] :
    (zeroLocus K (N.symbolIdeal P)).Nonempty ↔
      ∃ (A : N.Recoupling K) (B : BraidingSymbols A) (x : U → K),
        ∀ p ∈ P, aeval (N.symbolPoint A B x) p = 0 := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨hv,hp⟩ := (N.mem_symbolZeroLocus P v).mp h
    obtain ⟨A,B,x,rfl⟩ := (N.symbolResidual_eq_zero_iff v).mp hv
    exact ⟨A,B,x,hp⟩
  · rintro ⟨A,B,x,hp⟩
    exact ⟨_,(N.mem_symbolZeroLocus P _).mpr ⟨N.symbolResidual_symbolPoint A B x,hp⟩⟩

/-- Rational points over the original field. -/
theorem symbolZeroLocus_nonempty_iff :
    (zeroLocus k (N.symbolIdeal P)).Nonempty ↔
      ∃ (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k),
        ∀ p ∈ P, aeval (N.symbolPoint A B x) p = 0 :=
  N.symbolZeroLocus_extension_iff P k

/-- For finitely many variables, properness is equivalent to the existence of
a point over any given algebraically closed extension of the ground field.
The additional equations can form an infinite set. -/
theorem symbolIdeal_ne_top_iff_extension [Finite U] (K : Type z)
    [Field K] [Algebra k K] [IsAlgClosed K] :
    N.symbolIdeal P ≠ ⊤ ↔
      ∃ (A : N.Recoupling K) (B : BraidingSymbols A) (x : U → K),
        ∀ p ∈ P, aeval (N.symbolPoint A B x) p = 0 :=
  (Affine.polynomial_ne_top_iff_extension _ K).trans (N.symbolZeroLocus_extension_iff P K)

/-- The ideal test over an algebraically closed ground field. -/
theorem symbolIdeal_ne_top_iff [Finite U] [IsAlgClosed k] :
    N.symbolIdeal P ≠ ⊤ ↔
      ∃ (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k),
        ∀ p ∈ P, aeval (N.symbolPoint A B x) p = 0 :=
  N.symbolIdeal_ne_top_iff_extension P k

end Points

end CatLib.FusionMultiplicity.Rules
