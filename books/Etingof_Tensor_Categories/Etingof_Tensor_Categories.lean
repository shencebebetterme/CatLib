/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 18:39:49 +08:00
-/
module

public import books.Etingof_Tensor_Categories.Reading.Chapter01  -- Abelian categories
public import books.Etingof_Tensor_Categories.Reading.Chapter02  -- Monoidal categories
public import books.Etingof_Tensor_Categories.Reading.Chapter03  -- ℤ₊-rings
public import books.Etingof_Tensor_Categories.Reading.Chapter04  -- Tensor categories
public import books.Etingof_Tensor_Categories.Reading.Chapter05  -- Representation categories of Hopf algebras
public import books.Etingof_Tensor_Categories.Reading.Chapter06  -- Finite tensor categories
public import books.Etingof_Tensor_Categories.Reading.Chapter07  -- Module categories
public import books.Etingof_Tensor_Categories.Reading.Chapter08  -- Braided categories
public import books.Etingof_Tensor_Categories.Reading.Chapter09  -- Fusion categories
public import books.Etingof_Tensor_Categories.Examples  -- Worked examples of fusion and modular categories

/-!
# Tensor Categories

Pavel Etingof, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik.
Page references use the printed folios of the supplied AMS authors’ final version.
Printed p. 1 is PDF page 18 when counting the cover as page 1.
For corrected statements and hypotheses see the authors’
[November 2026 errata](https://math.mit.edu/~etingof/EGNOcorr.pdf).

Read the entries in the book's order. Hover over a checked name for its type or use F12
to open its definition or proof. The [coverage registry](Coverage.md) lists the exact
scope and remaining dependencies by EGNO number. “Partial proof” identifies a proved
part or restricted case. “Statement only” may be followed by related ingredients.
Conjectures and questions retain their status in this edition. The [axiom ledger](Axioms.tsv)
records the dependency report for each checked name or expression in Chapters 1–9.

In the duality notation, EGNO's `X*` has evaluation `X* ⊗ X ⟶ 𝟙`. Its Mathlib name
is `HasRightDual.rightDual X`, written `Xᘁ`. For the unit, Mathlib writes `𝟙_ C`.
-/
