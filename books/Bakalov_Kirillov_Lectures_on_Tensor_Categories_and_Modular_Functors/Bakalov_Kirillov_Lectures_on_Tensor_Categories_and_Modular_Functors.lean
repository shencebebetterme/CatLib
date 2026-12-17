/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 22:45:57 +08:00
-/
module

public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Introduction  -- Introduction
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter01  -- Braided Tensor Categories
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter02  -- Ribbon Categories
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter03  -- Modular Tensor Categories
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter04  -- 3-Dimensional Topological Quantum Field Theory
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter05  -- Modular Functors
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter06  -- Moduli Spaces and Complex Modular Functors
public import books.Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.Reading.Chapter07  -- Wess–Zumino–Witten Model

/-!
# Lectures on Tensor Categories and Modular Functors

Bojko Bakalov and Alexander Kirillov, Jr., AMS University Lecture Series 21 (2001).

Page numbers refer to printed folios. The introduction begins on PDF page 7.
In the supplied scan printed pp. 2 and 94 are missing, and pp. 4 and 96 occur
twice. Notes at the affected entries identify the supplementary source.

The reading modules follow the printed sections. Hover on a checked declaration
for its type and use go-to-definition to open its proof in Mathlib or CatLib.
**Statement only** marks a printed result whose full proof is still outstanding
in this project. An explicitly identified ingredient or special case has the
scope of its Lean type.

The accompanying `Coverage.md` reviews every remaining marker from revision
`00dbfca` in printed order, with links to these chapters and the precise
scope of each match. The second review follows the 84 partial entries at
`e9d4911`. It includes the arbitrary-rank affine orbit and sign calculations
in §3.3, rational splitting for the torus and the Lie-generator proof in §7.3.
The third review follows all 75 entries unchanged at `a4e8255`. It separates
proofs of the printed claim from deductions with unproved inputs and from
special cases. See 5.3.9 and 7.2.2 for corrections to the printed arguments.
The recheck against expanded CatLib records the new evidence for 52 entries
and identifies which steps still require the geometric or affine construction.

## Where the proofs live

* Chapters 1–2 use CatLib's strictification, quantum group and ribbon infrastructure.
  `CatLib.LieTheory.EnvelopingAlgebra.SplitCasimir` proves the infinitesimal braid relation.
  `CatLib.LieTheory.KZCurvature` proves flatness on finite configuration spaces.
  `CatLib.LieTheory.HighestWeight.ClebschGordan` treats the integral character ring.
  `CatLib.Models.SlTwo.GenericClebschGordan` gives all products of string
  classes in the quantum Grothendieck ring when q² has infinite order.
  `CatLib.TensorCategory.Ribbon.DrinfeldComparison` accounts for the direction of ψ.
  The analytic KZ construction, Drinfeld–Kohno equivalence and ribbon-tangle
  evaluation theorem remain open.
* In Chapter 3 the book reverses the first Hopf-link color and uses the positive
  twist. `CatLib.Modular.OrientedHopfLink` proves the modular relations and their
  linear lift in this convention. `ComplexHopfLink` proves the complex cubic
  identities before imposing invertibility. `EncirclingProjector` and `HopfLinkEquiv`
  give the two-strand projector and the scalar-extended fusion algebra.
  `CatLib.Models.GradedVec.Twist.DoubleTransport` proves the transporter formula
  and the dual-label theorem in the center model of the finite group double.
  `CatLib.Models.WZW.AllTypes` constructs the modular category supported on the alcove
  in a trace quotient. Its identification with the book's tilting quotient remains open.
* Chapters 4–5 use the modular-group presentation, the handle vacuum, sewing
  calculations and corepresentability of finite-support functors. Kirby invariance,
  Turaev's field theory and the Moore–Seiberg reconstruction remain open.
* Chapters 6–7 check dual insertion at infinity, current-algebra coinvariants,
  logarithmic actions on thickenings and continuity for Tate lattices.
  The quantum WZW model supplies three-point ranks, vacuum insertion and
  twists for every simple type and level. Their comparison with the affine
  conformal blocks is still open.
  `CatLib.CommutativeAlgebra.FreeThickenings` proves the local freeness
  criterion over Noetherian local rings. The comparison of topological
  and analytic modular functors, WZW factorization and the determinant-line
  central charge theorem await full proofs.
-/
