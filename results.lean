module

public import results.Foundations
public import results.Fusion
public import results.Modular
public import results.Algebras
public import results.Symmetry
public import results.WittTheory
public import results.Finiteness
public import results.Models
public import results.RepresentationTheory
public import results.TQFT

/-! # Selected CatLib definitions and theorems

Use `import results` for the whole index, `import results.TQFT` for a topic,
or `import results.TQFT.SurfaceStates` for a single reader. Each topic index
lists its readers in suggested reading order.

Start with `results.Foundations.TensorCategories` for the assumptions of
`CatLib.FusionCategory`. Each `#check` displays the original declaration
with its hypotheses. Use Go to Definition on the name to reach the proof.

For examples of recoupling, follow `results.Models.FusionSpaces` from fusion
rules to the matrices of associators and braidings, then open
`results.Models.ConcreteFusionCategories`.
-/
