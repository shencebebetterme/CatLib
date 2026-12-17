/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 23:49:19 +08:00
-/
module

public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter01  -- Introduction
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter02  -- Lie Groups: Basic Definitions
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter03  -- Lie Groups and Lie algebras
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter04  -- Representations of Lie Groups and Lie Algebras
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter05  -- Structure Theory of Lie Algebras
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter06  -- Complex Semisimple Lie Algebras
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter07  -- Root Systems
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.Chapter08  -- Representations of Semisimple Lie Algebras
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.AppendixA  -- Root Systems and Simple Lie Algebras
public import books.Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.Reading.AppendixB  -- Sample Syllabus

/-!
# Alexander Kirillov, Jr. · Introduction to Lie Groups and Lie Algebras

The page references follow the supplied 177-page PDF. Its printed Arabic page numbers
coincide with the PDF page numbers, counting the title page as page 1.

The chapter readings cover all 378 numbered items, including definitions and worked
examples. Follow the imports in printed order. Hover over a checked name to read its type and use
Go to Definition (F12) to open its source. Entries marked **Statement only** give the
book's claim and identify any part for which this reader supplies a checked proof.
Examples with a narrower calculation say which part they verify.

The accompanying `Coverage.md` reviews all remaining markers from revision
`00dbfca` in printed order. It links each to the relevant reading module
and identifies the checked ingredients of unfinished proofs. The second
review follows the 141 partial entries at `e9d4911`. The recheck against
expanded CatLib adds three previously missed markers (3.10, 3.51 and 7.55)
and records nine completed proofs, including the rotations in 3.10.

## Where the proofs live

* Chapters 2–4 use `CatLib.LieTheory.LieGroups` for invariant fields and
  `CatLib.RepresentationTheory.Unitary` for compact group representations.
  `CatLib.LieTheory.SurjectiveDifferential` gives the range theorem for
  Lie homomorphisms. `ClosedImage` treats covering kernels and closed
  immersed subgroups. `RightBracket` compares the two invariant brackets.
  `CoordinateRotations` computes the three matrix exponentials and
  `RealLine` classifies finite-dimensional complex representations of ℝ.
  `CatLib.RepresentationTheory.CompactAveraging`
  proves complete reducibility by integration over the compact group.
  `HaarProjection` and `CharacterNorm` compute the character inner product,
  multiplicities and Schur orthogonality for compact groups.
  The spherical Laplacian and its rotation symmetry are in
  `CatLib.Analysis.SphericalLaplacian`. The general Lie subgroup and integration
  theorems still require geometric arguments.
* Chapter 5 uses `CatLib.LieTheory.EnvelopingAlgebra.FilteredPBW` to prove
  the ordered monomial basis theorem in any characteristic. The basis
  gives the multiplication isomorphism for complementary subalgebras.
  `PrincipalSymbol` constructs the graded PBW maps in every degree,
  proves multiplicativity and deduces the absence of zero divisors.
  `CatLib.LieTheory.InvariantFlag` constructs a simultaneous triangular
  basis, and `DerivedNilpotent` proves the derived algebra criterion.
* Chapters 5–6 use the radical quotient in `CatLib.LieTheory.SolvableSeries`
  and the scalar action of solvable ideals in `CatLib.RepresentationTheory.Chevalley`.
  `CatLib.LieTheory.CompleteReducibility` proves Weyl's theorem and the first
  Whitehead lemma. Applying complete reducibility to the adjoint image in
  `CatLib.LieTheory.Reductive` splits off the center of a reductive algebra.
  Chapter 6 proves intrinsic Jordan decomposition and reductivity of the
  zero-root subalgebra.
* Chapters 7–8 and Appendix A use `CatLib.LieTheory.RootSystem` and
  `CatLib.LieTheory.HighestWeight`. See `InversionLength` and
  `ChamberGalleries` for minimal words, walls and dominant weights.
  `WeightReflection` proves Weyl invariance of multiplicity, and
  `FiniteIntegrable` applies the Lie-generator criterion to cyclic modules.
  Chapter 7 computes squared root-length ratios for the listed Dynkin types.
  Chapter 8 proves the Weyl denominator identity in the integral group algebra.
  The Casimir calculation is explicit for sl₂ and for a supplied normalized
  root basis. The general normalization, classification and irreducible
  character formula retain their scope notes.

The literature survey (pp. 155–157) gives references before the appendices. Appendix B
points back to the chapter readings by lecture. Exercises are outside this reader.
-/
