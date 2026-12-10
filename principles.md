# CatLib implementation principles

Each extension should prove its target theorem and expand CatLib's reusable mathematical infrastructure along the way.

1. Inspect the existing CatLib and Mathlib APIs before introducing new definitions.
2. Identify the mathematical prerequisites and construct a dependency graph.
3. Develop missing prerequisites as independent, reusable definitions and theorems.
4. State intermediate results at their natural level of generality, rather than specializing them to the target theorem.
5. Preserve the existing typeclass hierarchy and ensure compatibility between inherited structures.
6. Use established literature as mathematical guidance, but do not unnecessarily follow the proof or organization of a particular paper.
7. Do not introduce new axioms, `sorry`, or hypotheses that effectively assume the target conclusion.
8. Ensure that the theorem concerns actual categorical objects and functors, rather than merely their numerical invariants.
9. Add appropriate documentation, source references, and standalone client tests. In docstrings for mathematical definitions, classes, and theorems, pair a brief explanation with the defining map, identity, or universal property. Introduce the notation needed to read the formula. In Lean comments, write formulas in backticks using Lean notation and Unicode, for example `X ⊙ₗ M` or `s ≫ μ[A] = 𝟙 A`. Avoid LaTeX commands and dollar delimiters.
10. Build all affected modules and audit the axioms of the final theorem.
