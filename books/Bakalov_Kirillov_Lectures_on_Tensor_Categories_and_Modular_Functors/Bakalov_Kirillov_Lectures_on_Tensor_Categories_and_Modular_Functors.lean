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

## Where the proofs live

* Chapters 1–2 start with Mathlib's monoidal, braided and rigid categories. `CatLib.CategoryTheory.CoherentFamily`
  constructs the category of coherent families, and `CatLib.TensorCategory.Ribbon.SimpleDimension`
  proves nonvanishing of a split simple object's ribbon dimension. The general Drinfeld–Kohno equivalence and the
  ribbon-tangle evaluation theorem are recorded as statements.
* Chapter 3 derives diagonalization and the normalized Verlinde formula in `CatLib.Modular.Verlinde`
  from the integral basis and character table of a `ModularDatum`. It also compares the level-two sine matrix with the categorical Ising
  example. Constructing the full datum for an arbitrary BK modular category, the
  quantum double, and the root-of-unity tilting quotient requires further proofs.
* Chapters 4–5 check surgery normalizations, sewing calculations, and the relation
  between rigid and weak duals. Kirby invariance, Turaev's field theory and the
  Moore–Seiberg reconstruction remain statement-only entries.
* Chapters 6–7 check examples of logarithmic monodromy, affine-current cocycles,
  and coinvariants. The comparison of topological with analytic modular functors,
  WZW factorization and the determinant-line central charge theorem await full proofs.
-/
