# Contributing mathematics to CatLib

A contribution should serve two readers. Someone studying the source should be able to find its numbered result and follow the argument. Someone working on a new problem should be able to import the result by subject and apply it from its Lean statement. This workflow applies to a new proof from a printed text, a port from another Lean library, and a refactor that brings several sources together.

## 1. Decide what to integrate

Start with one result or a group of results that share a construction or proof. Record the source edition or revision, section and theorem number, hypotheses, and conclusion. For existing Lean code, also record the repository, commit, module and declaration. Search Mathlib and CatLib by mathematical concept, statement and equivalent formulations. Two declarations with different names may already prove the same thing.

| What the comparison shows | Contribution to make |
| --- | --- |
| An existing declaration proves the source statement directly | Point the reader to it. Add a short corollary if the source formulation needs a change of notation or hypotheses. |
| Several proofs use the same argument | Prove the common theorem under the hypotheses the argument uses. Derive the source versions and migrate existing callers that benefit. |
| The source supplies a new construction or theorem | Implement it in the appropriate subject module and expose the properties a downstream proof needs. |
| The proof covers a special case or assumes an open result | State the restriction or assumption explicitly. Record the remaining claim with its proof status in the reader or coverage notes. |

For a port, inspect the proof dependencies as well as the statement. Pin the upstream reference and preserve the applicable license and attribution when adapting code. For tables or generated coefficients, identify the versioned data and its label order. Use the repository's pinned toolchain and dependencies. Explain any proposed dependency change separately. See the [upstream comparison](docs/upstream-coverage.md) and an [attributed proof adapted to CatLib](CatLib/Models/TambaraYamagami/Pentagon.lean).

## 2. Put the mathematics where it will be used

- **Shared results** belong under `CatLib/` by concept and dependency. Look for an existing Mathlib abstraction first. Put a general lemma in the lowest layer that can state and prove it. Give a specialized theorem its own name when its formulation matters to users.
- **Models** belong under `CatLib/Models/`. Expose the construction, its defining equations, and the identifications needed to use it. Classification proofs may import models. Keep classification out of a model's entire import chain so that higher-rank constructions can reuse the model independently.
- **Source presentations** belong under `books/` and `papers/`. Preserve numbering, local notation, and the author's order of argument. Use a reference, a corollary, or a sequence of named proof steps as the passage requires. If a different proof establishes the conclusion, say which parts of the author's argument are formalized. A library-only port can cite its upstream declaration without creating a new reader.
- **Imports and compatibility** are part of the interface. Export a new public module from the appropriate subject entry point, and connect a new reader to its index. Keep dependencies pointing from readers to CatLib to Mathlib. When moving an existing result, preserve its public name and import path where practical, or migrate callers and document the change. See the [library entry points](README.md#use-a-mathematical-result), [book index](books.lean) and [paper index](papers.lean).

## 3. Translate conventions and prove the connection

Use CatLib's existing classes when they supply exactly the hypotheses. Keep weaker results general. Pass a pivot, ribbon, basis, or equivalence explicitly when the result constructs or compares choices. Document the public statement's parameters and conventions. Split a substantial proof at the mathematical steps a reader will want to cite.

If two presentations differ, prove the translation. A label permutation should identify all relevant coefficients. A change of basis should account for the gauge. A comparison of modular data should specify the normalization of S, the dual-label convention and the direction of the twist. Claim a categorical equivalence only with a functor, an equivalence, and the required structure-preservation proofs.

For example, the level-two affine rule and the Ising model have matching S entries after relabeling. Their spin twists differ. CatLib records both facts so a downstream user can tell exactly which data transfer. [S-matrix comparison](CatLib/Modular/SlTwo/LevelTwo.lean) · [Twist comparison](CatLib/Modular/SlTwo/LowLevels.lean)

## 4. Validate the public result

Build the changed module first, then all three targets from the repository root. For example, for a change to the affine fusion table, run

```sh
lake build CatLib.Modular.SlTwo.Table
lake build CatLib books papers
```

Compile a small client using the intended public import. Apply the theorem or construct its output with the advertised assumptions. For hierarchy changes, check inference, competing local choices and definitional equality along shared inheritance paths. For model comparisons, check the actual labels and normalizations. The clients under `Tests/` run separately from the library build. Run the ones relevant to the change, for example

```sh
lake env lean Tests/UpstreamIntegration.lean
lake env lean Tests/UpstreamCoverage.lean
lake env lean Tests/CategoryHierarchy/Basic.lean
```

Check the transitive axioms of principal new proofs with `#print axioms` or the existing `Lean.collectAxioms` client. The [integration client](Tests/UpstreamIntegration.lean) checks its listed results against `propext`, `Classical.choice` and `Quot.sound`. A proof with `sorryAx` is unfinished. Disclose any additional mathematical axiom or reliance on native computation, including dependencies inherited from upstream. Keep finite certificates and their inputs reproducible.

## 5. Hand the change to a reviewer

Keep the commit focused on one mathematical contribution and its readers, clients and documentation. Include the following in the pull request or commit description.

- The source locator and the corresponding public Lean declarations.
- The existing results reused, the new result proved, and any stronger hypotheses or remaining gaps.
- The reusable import path, the reader entry when applicable, and any changes to existing callers.
- The validation commands run, their outcomes, and any proof dependencies worth inspecting.

Before merging, follow one result in both directions. Start with the source citation or numbered reader entry and trace it to the Lean proof. Then start from the subject import alone and use the result in a downstream statement.
