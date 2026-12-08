module

public import Books.Etingof_Tensor_Categories.Reading.Chapter01  -- Abelian categories
public import Books.Etingof_Tensor_Categories.Reading.Chapter02  -- Monoidal categories
public import Books.Etingof_Tensor_Categories.Reading.Chapter03  -- ℤ₊-rings
public import Books.Etingof_Tensor_Categories.Reading.Chapter04  -- Tensor categories
public import Books.Etingof_Tensor_Categories.Reading.Chapter05  -- Representation categories of Hopf algebras
public import Books.Etingof_Tensor_Categories.Reading.Chapter06  -- Finite tensor categories
public import Books.Etingof_Tensor_Categories.Reading.Chapter07  -- Module categories
public import Books.Etingof_Tensor_Categories.Reading.Chapter08  -- Braided categories
public import Books.Etingof_Tensor_Categories.Reading.Chapter09  -- Fusion categories
public import Books.Etingof_Tensor_Categories.Examples  -- Worked examples of fusion and modular categories

/-!
# Tensor Categories

Pavel Etingof, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik.
Page references use the printed folios of the supplied AMS authors’ final version.
Printed p. 1 is PDF page 18 when counting the cover as page 1.
For corrected statements and hypotheses see the authors’
[November 2026 errata](https://math.mit.edu/~etingof/EGNOcorr.pdf).

Read the entries in the book's order. Hover over a checked name for its type or use F12
to open its definition or proof. “Statement only” marks a book result whose full proof
is still open in this library. A named ingredient or special case has its own scope in
the entry. Conjectures and questions retain their status in this edition.

In the duality notation, EGNO's `X*` has evaluation `X* ⊗ X ⟶ 𝟙`. Its Mathlib name
is `HasRightDual.rightDual X`, written `Xᘁ`. For the unit, Mathlib writes `𝟙_ C`.
-/
