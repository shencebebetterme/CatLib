# Contributing mathematics to CatLib

A contribution should serve two readers. Someone studying the source should be able to find its numbered result and follow the argument. Someone working on a new problem should be able to import the result by subject and apply it from its Lean statement. This workflow applies to a new proof from a printed text, a port from another Lean library, and a refactor that brings several sources together.

## 1. Decide what to integrate

Start with one result or a group of results that share a construction or proof. Record the source edition or revision, section and theorem number, hypotheses, and conclusion. For existing Lean code, also record the repository, commit, module and declaration. Search Mathlib and CatLib by mathematical concept, statement and equivalent formulations. Two declarations with different names may already prove the same thing.

| What the comparison shows | Contribution to make |
| --- | --- |
| An existing declaration proves the source statement directly | Point the reader to it. Add a short corollary if the source formulation needs a change of notation or hypotheses. |
| Several proofs use the same argument | Prove the common theorem under the hypotheses the argument uses. Derive the source versions and migrate existing callers that benefit. |
| The source supplies a new construction or theorem with an independent mathematical use | Implement it in the appropriate subject module and expose the properties a downstream proof needs. |
| The proof covers a special case or assumes an open result | State the restriction or assumption explicitly. Record the remaining claim with its proof status in the reader or coverage notes. |

For a port, inspect the proof dependencies as well as the statement. Pin the upstream reference and preserve the applicable license and attribution when adapting code. For tables or generated coefficients, identify the versioned data and its label order. Use the repository's pinned toolchain and dependencies. Explain any proposed dependency change separately. See the [upstream comparison](docs/upstream-coverage.md) and an [attributed proof adapted to CatLib](CatLib/Models/TambaraYamagami/Pentagon.lean).

## 2. Decide where material belongs

**Place material according to what it describes.** Mathematics that can be stated and used independently of its source belongs in `CatLib/`. Material whose meaning or purpose depends on a particular text belongs with that text.

When the proof of a special case works under weaker hypotheses, extract the general theorem and derive the original case as a corollary.

| Material | Location |
| --- | --- |
| General definitions, constructions, theorems, and reusable proof methods | The module for the mathematical subject under `CatLib/`. |
| Navigation to a central definition or a main theorem of CatLib | Group related declarations in a subject file under `results/`, imported by [the theorem index](results.lean). Use section headings as a topic grows. Give each statement a short mathematical comment and use `#check` on its original declaration. |
| A reusable concrete model, the data that define it, and the properties needed to work with it | The model's module under `CatLib/Models/`. |
| A book's notation, numbered statements, worked examples, and calculations or data specific to its argument | The corresponding chapter under `books/`, in the author's order. |
| A paper's hypotheses for a particular application, numbered results, case analyses, and supporting data specific to its proof | The paper’s `Main.lean` in source order. Put substantial paper-specific developments in `Impl/`. Follow the [paper catalog conventions](papers/README.md#adding-a-paper) for naming and navigation. |

When a passage serves both purposes, put the reusable statement and proof in the subject module. Import it in the reader and derive the source formulation there, with its original notation and numbering.

### Headers for new Lean files

Run `python scripts/lean_headers.py CatLib/Example.lean` from the repository root with
the paths of your new files. Do this before recording source line numbers. The five-line
header uses the Git author and the local file creation time, or the current time on systems
without a creation timestamp. Existing attribution blocks are preserved.

To add missing headers automatically on the first commit in a clone, run
`git config --local core.hooksPath .githooks` once. The hook requires Python 3.9 or later.
It skips `vendor/` and `.lake/` and leaves unstaged edits out of the commit.

## 3. Keep imports close to the mathematics

Choose the smallest set of assumptions that makes a construction meaningful. For example,
[`RightModules`](CatLib/TensorCategory/Module/InternalRightModules.lean) needs a monoidal
category, [regular module maps](CatLib/TensorCategory/Module/RegularModuleHom.lean) use
linearity, and [tensoring two right modules](CatLib/TensorCategory/Condensation/ModuleTensor.lean)
uses the braiding and a commutative algebra. State each result at the level where its proof works.

Import the module that provides each essential definition or instance. Use subject entry points
such as [`CatLib.FusionCategory.AlgebraModules`](CatLib/FusionCategory/AlgebraModules.lean)
to collect these files for clients. Keep a standalone test with only the intended imports.
When an unwanted dependency has previously slipped in, use `assert_not_exists` on a
representative declaration as in [the foundation tests](Tests/ModuleFoundations.lean).

To export a new result through `import CatLib`, add its `public import` to the closest
[subject entry point](README.md#choose-a-subject-import). For example,
[`CatLib.TensorCategory.Module.Cohomology`](CatLib/TensorCategory/Module/Cohomology.lean)
collects Hochschild calculations and the Ocneanu vanishing theorem. Keep applications
that use low-rank classification separate from general constructions. The
[grading client](Tests/GradingImports.lean) checks this boundary and the
[root client](Tests/SubjectExports.lean) checks that the applications remain accessible.

Write formulas in Lean comments using Unicode notation in backticks. For example, the two
maps in the regular module adjunction are `f ↦ η[A] ≫ f.f` and `g ↦ (λ_ A).inv ≫ g ▷ A ≫ M.a`.
Include a short explanation of the objects and the role of the maps.
