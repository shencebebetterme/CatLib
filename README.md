# CatLib

**A Lean 4 Library for Tensor Categories, Higher Categories and Topological Quantum Theory**

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-315B7D)](lean-toolchain)
[![Mathlib 4.35.0](https://img.shields.io/badge/Mathlib-4.35.0-366B60)](lakefile.toml)
[![EGNO direct result checks](https://img.shields.io/badge/EGNO%20direct%20checks-400%2F401-366B60)](books/Etingof_Tensor_Categories/Coverage.md)

*From categorical foundations to formally verified mathematical research.*

CatLib is, to our knowledge, the largest formal library dedicated to tensor category theory.
Built on Mathlib, it lets you use the same definitions of fusion, braiding and duality to
construct WZW categories, classify fusion rings and prove new theorems about topological order.

| [Browse theorems](results/README.md) | [Explore research papers](papers/README.md) | [Read EGNO](books/Etingof_Tensor_Categories/Coverage.md#coverage-by-chapter) |
| --- | --- | --- |
| **55 subjects** organized by mathematical question | **175 indexed papers** with Lean readers | **99.75%** of numbered results have direct Lean checks |

[Mathematical highlights](docs/MathematicalHighlights.md) · [Try CatLib](#try-catlib) · [Proof coverage](#proof-coverage-and-verification) · [Install](#build-catlib) · [Choose an import](docs/UsingCatLib.md)

<!-- core-stats -->
| Core modules | Definitions | Theorems and lemmas | Lines of Lean code |
| ---: | ---: | ---: | ---: |
| **18,691** | **37,499** | **98,297** | **1,706,233** |

<details>
<summary>Inside the core library and the 21,125 Lean files in the repository</summary>

| Core directory | Modules | Core directory | Modules |
| --- | ---: | --- | ---: |
| [FusionCategory](CatLib/FusionCategory/) | 5,187 | [Modular](CatLib/Modular/) | 793 |
| [TensorCategory](CatLib/TensorCategory/) | 3,208 | [RepresentationTheory](CatLib/RepresentationTheory/) | 393 |
| [CategoryTheory](CatLib/CategoryTheory/) | 2,106 | [GroupTheory](CatLib/GroupTheory/) | 374 |
| [TwoCategory](CatLib/TwoCategory/) | 1,486 | [Classification](CatLib/Classification/) | 373 |
| [HopfAlgebra](CatLib/HopfAlgebra/) | 1,470 | [BraidGroup](CatLib/BraidGroup/) | 313 |
| [Models](CatLib/Models/) | 1,068 | [OperatorAlgebra](CatLib/OperatorAlgebra/) | 273 |

Core counts cover CatLib/ only. Definitions include abbreviations. The script counts
explicit declarations in source files and excludes blank and comment-only lines.
The repository total also includes readers, tests, scripts and vendored libraries.

</details>
<!-- /core-stats -->

## Flagship achievements

### 01 · **Complete formalization of EGNO**

Follow Etingof, Gelaki, Nikshych and Ostrik’s *Tensor Categories* through
[all nine chapters](books/Etingof_Tensor_Categories/Etingof_Tensor_Categories.lean) in printed order.
Lean directly checks **207/207 definitions** and **400/401 numbered results**.
The [coverage register](books/Etingof_Tensor_Categories/Coverage.md#coverage-by-chapter)
records **398 fully proved, two partially proved and one withdrawn**.
The formalization also uncovered [two corrections to Chapter 8](#research-highlights).

### 02 · WZW modular tensor categories for all simple Lie types

Choose any of the four classical series or five exceptional types and any nonnegative
integer level. Lean can already supply the modular tensor category.

```lean
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory

noncomputable section

example (g : DynkinType) (k : ℕ) :
    ModularTensorCategory ℂ (W g k) :=
  inferInstance
```

The [quantum-group construction](CatLib/Models/WZW/AllTypes.lean) identifies the simple objects
with alcove weights and computes their dimensions, duals, twists, normalized S-matrix and
Verlinde multiplicities. For example, in type $A_2$ at level 3, the adjoint simple occurs
[exactly twice in its own tensor square](Tests/WZWAllTypes.lean).

For SU(2) at positive level the [ADE classification](results/ADEModuleGraphs.lean)
includes E₇ at level 16 and E₈ at level 28. The
[tensor category comparison guide](docs/TensorCategoryComparisons.md) explains
which Temperley–Lieb and quantum group comparisons preserve the tensor structure.
It also records the hypotheses behind the center, extension and character ring results.

### 03 · Classification of low-rank fusion rings

Which multiplication tables can arise from complex fusion categories?
Up to based-ring isomorphism, the answer is **two in rank 2, five in rank 3 and fifteen in rank 4**.
The [classification proofs](docs/papers/GrothendieckRings.md) combine explicit realizations
with obstructions to categorification. Already in rank two, $X^2=1+2X$ defines an associative
based ring that no complex fusion category can realize.

### 04 · Rigidity and finiteness theorems

[Ocneanu rigidity](results/DavydovYetter.lean) follows from the vanishing of positive-degree
Davydov–Yetter cohomology. Fixing the fusion rules leaves only
[finitely many categorifications](results/OcneanuFiniteness.lean) up to linear tensor equivalence.
For complex modular tensor categories, **a rank bound alone suffices**.
The [proof of modular rank-finiteness](CatLib/FusionCategory/Finiteness/RankFiniteness.lean)
uses a unit equation to bound the possible fusion tables.

### 05 · Fusion 2-categories and higher Morita theory

The [reconstruction theorem](CatLib/TwoCategory/Reconstruction.lean) recovers a finite semisimple
2-category over an algebraically closed field of characteristic zero as the 2-category of
modules over the endomorphism category of a generator. In the connected case **any simple
object** can serve as that generator.

The [higher category library](CatLib/TwoCategory/README.md) develops Gray monoids, higher
centers and [higher anyon condensation](docs/MathematicalHighlights.md#higher-morita-theory-and-anyon-condensation).
In the Deligne model of 2Vect, loops on the regular local module of a braided fusion category
recover its Müger center.

### 06 · Topological order and anyon condensation

Two complex fusion categories are [categorically Morita equivalent](CatLib/FusionCategory/Center/MoritaCriterion.lean)
exactly when their Drinfeld centers are braided equivalent. CatLib develops
[Müger’s theorems](results/ModularCategories.lean), [condensable algebras and local modules](results/AnyonCondensation.lean),
[Witt groups](results/Witt.lean) and [gauging of categorical symmetries](results/CategoricalSymmetry.lean).
The [congruence subgroup theorem](results/IndicatorsAndCongruence.lean) identifies the exact
level of the projective modular representation from the orders of the simple twists.

For a finite modular datum with an integral row basis over an algebraically closed field,
[realizability at any rank](docs/ModularLifts.md#recognition-by-matrix-equations)
is equivalent to a single finitely generated polynomial ideal being proper.
The equations use the same associator and braiding for all fusion channels.

### 07 · Four-dimensional topological state sums

CatLib constructs [categorical 10j forms and state-sum contractions](CatLib/TwoCategory/StateSum.md).
For pointed models it proves invariance under the **1–5, 2–4 and 3–3 Pachner moves**
and independence of the cocycle representative. For every finite group $G$ and normalized
4-cocycle, the [four-sphere calculation](CatLib/TwoCategory/StateSum/Pointed/Sphere.lean)
gives $Z_{G,\pi}(S^4)=1/|G|$.

### 08 · Formalization of contemporary mathematical research

Can the rank and universal grading group of a fusion category tell you whether it admits
a pivotal structure? **Even together they cannot.** The [simultaneous realization theorem](papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean)
realizes any finite list of pivotal heights, including infinity, at a common rank
with isomorphic universal grading groups. Height zero allows a spherical structure.
Infinite height rules out every pivotal structure.

## Mathematical coverage map

The arrows show how mathematical ideas connect across the library.

```mermaid
flowchart TD
    A["Category theory and linear algebra"] --> B["Tensor categories"]
    H["Hopf algebras and representation theory"] --> B
    B --> F["Fusion categories"]
    B --> M["Module categories and Morita theory"]
    F --> R["Fusion rings and classification"]
    F --> Z["Braided and modular tensor categories"]
    H --> W["Quantum groups and WZW models"]
    W --> Z
    N["Number theory"] --> R
    N --> Z
    M --> Z
    M --> T["Fusion 2-categories and higher Morita theory"]
    Z --> C["Anyon condensation and topological order"]
    T --> C
    T --> S["Four-dimensional state sums"]
```

Explore [fusion categories](docs/MathematicalHighlights.md#fusion-categories),
[modular tensor categories](docs/MathematicalHighlights.md#modular-tensor-categories) or
[fusion 2-categories](docs/MathematicalHighlights.md#fusion-2-categories) in depth.
The [model library](CatLib/Models/) includes pointed categories, twisted quantum doubles,
Tambara–Yamagami categories and WZW families.

## Research highlights

The [paper catalog](papers/README.md) lists all papers by date. Two collections
have their own guides, the [113 thematic papers](docs/papers/README.md) and the
[52-paper expansion on fusion and modular categories](docs/papers/Expansion.md).

The expansion covers exact sequences and factorizations, Hopf monads, character theory
and modular invariants. Its [progress notes](docs/papers/Expansion.md#progress) identify
the results proved in Lean, any extra hypotheses, corrections and open questions.

| Research project | What Lean verifies |
| --- | --- |
| [*Exact factorizations and extensions of finite tensor categories*](papers/P20220215_Basak_Gelaki_FiniteFactorizations/README.md) | Basak and Gelaki’s Questions 3.4 and 3.12. If two tensor subcategories intersect trivially, the tensor product of a simple object from each is simple. Equality in the Frobenius–Perron dimension bound then characterizes exact factorization. |
| [*A Jordan–Hölder theorem for weakly group-theoretical fusion categories*](papers/P20150531_Natale_JordanHolder/README.md) | Natale’s Theorem 4.4. Any two composition series yield the same finite simple group factors up to isomorphism and permutation. |
| [*A Hierarchy of Fusion Categories by Pivotal Height*](https://hexagonmath.org/2612.02792v2) | [Theorems A–D and Section 10](papers/P20261216_Shen_PivotalHeight/README.md), including the rank-24 example and the sharp ranks for pointed gluing. |
| [*Grothendieck Rings of Fusion Categories of Rank Four*](papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Impl/Classification.lean) | Exhaustive classification of the fifteen possible based rings. |
| [*Pivotal and Spherical Structures on Fusion Categories*](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md) | Explicit examples of a nonpivotal fusion category and a pivotal one admitting no spherical structure. |
| [*The Morita Class of the Fibonacci Hecke Category of Type A₃*](papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/README.md) | Main classification and equivalence results under the stated realization hypotheses. |
| [*Frobenius Divisibility for Fusion Categories and Their Module Categories*](papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/README.md) | Unconditional braided and pointed cases. The general reduction uses four geometric inputs. |
| [EGNO mathematical audit](books/Etingof_Tensor_Categories/Coverage.md) | Two further corrections. The finite-dimensional classification in [Proposition 8.11.2](books/Etingof_Tensor_Categories/Reading/Chapter08.lean#L778) needs fiber compatibility. [Lemma 8.22.1](books/Etingof_Tensor_Categories/Reading/Chapter08.lean#L1328) requires a nonzero object. |

## Try CatLib

After [installation](#build-catlib), save any one of the three Lean examples on this page
as `Example.lean`. From the repository root, build the imports and check the file.

```sh
lake build CatLib.Models.WZW CatLib.FusionCategory.Finiteness.RankFiniteness CatLib.TwoCategory
lake env lean Example.lean
```

### Inspect modular rank-finiteness

Inspect the hypotheses of the finiteness theorem and ask Lean which axioms its proof uses.

```lean
import CatLib.FusionCategory.Finiteness.RankFiniteness

open CatLib

#check ModularRankModel.finite
#print axioms ModularRankModel.finite
```

### Reconstruct a finite semisimple 2-category

Compare the general existence theorem with the connected case. The last command
recovers a braided fusion category by taking endomorphisms of the tensor unit.

```lean
import CatLib.TwoCategory

open CategoryTheory CatLib CatLib.TwoCategory

#check Comparison.exists_reconstruction
#check Comparison.reconstructionAtSimple
#check Gray.IsFusion.omega
```

### Prove a new corollary

**Every complex fusion category of rank three with rational global Frobenius–Perron
dimension is multiplicity-free.** A repeated summand would force the even $E_6$ fusion
ring, whose global Frobenius–Perron dimension is $6+2\sqrt{3}$.
[Follow the proof](docs/MathematicalHighlights.md#try-catlib) or
[run the complete Lean file](Tests/Readme.lean).

## Proof coverage and verification

Run the [axiom audit](scripts/audit_catlib.lean) on the declarations exported by CatLib
modules in the import closure of `import CatLib`. It fails on any dependency outside
`propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`.

```sh
lake build +CatLib
lake env lean scripts/audit_catlib.lean
```

Axiom checks report proof dependencies. The following reviews compare theorem statements,
hypotheses and constructions with their mathematical sources.

- **EGNO.** The [remaining obligations](books/Etingof_Tensor_Categories/Coverage.md#remaining-proof-obligations)
  concern Theorem 7.12.23 and Proposition 8.11.2. The authors withdrew Lemma 8.10.5.
  See the [axiom ledger](books/Etingof_Tensor_Categories/Axioms.tsv) and [verification instructions](books/Etingof_Tensor_Categories/Coverage.md#verification).
- **WZW.** The [construction](CatLib/Modular/WZW/README.md) uses quantum groups.
  Equivalence with the affine representation category remains a separate problem.
- **Higher categories.** The [theorem audit](CatLib/TwoCategory/Audit/README.md) records the precise assumptions.
  [General nonpointed Pachner invariance](CatLib/TwoCategory/StateSum.md#scope-of-the-invariant) remains open.
- **Research papers.** The [verification guide](docs/papers/README.md#checking-the-proofs)
  explains how to inspect individual results, including hypotheses supplied as inputs.
  The [52-paper audit](docs/papers/Expansion.md#running-the-checks) checks the axiom dependencies
  of the declarations in each reader. A reader may cover only part of a paper.

To reproduce the source counts from the current Git commit, run
`python scripts/project_stats.py`. Use `--check` to verify the table and the
subject and paper counts, or `--write` to refresh them.

## Browse definitions and theorems

Open a subject in the [results index](results/README.md). Hover over a name after `#check`
in your Lean editor to see its hypotheses. Use **Go to Definition** to open the proof.
For a book or paper, start with the [textbooks](#textbooks) or [paper catalog](papers/README.md).

### Choose a subject import

Use `import CatLib` for the [main library](CatLib.lean) or a focused import such as
`import CatLib.Models.WZW`. The [import guide](docs/UsingCatLib.md) covers the category hierarchy,
module categories, concrete models and typeclass inference.
For selected modules, compare the [measured build times and imports](docs/TensorCategoryComparisons.md#compilation-cost-and-imports).

### Textbooks

| Book | Lean chapters | Proof coverage |
| --- | --- | --- |
| Etingof, Gelaki, Nikshych and Ostrik · *Tensor Categories* | [Chapters](books/Etingof_Tensor_Categories/Etingof_Tensor_Categories.lean) | [Results and errata](books/Etingof_Tensor_Categories/Coverage.md) |
| Bakalov and Kirillov · *Lectures on Tensor Categories and Modular Functors* | [Chapters](books/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.lean) | [Coverage review](books/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors/Coverage.md) |
| Kirillov · *An Introduction to Lie Groups and Lie Algebras* | [Chapters](books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.lean) | [Coverage review](books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Coverage.md) |

## Build CatLib

Install [Elan](https://github.com/leanprover/elan) to use the Lean version pinned in
[lean-toolchain](lean-toolchain). Then fetch the Mathlib cache and build a first subject.

```sh
git clone https://github.com/shencebebetterme/CatLib.git
cd CatLib
lake exe cache get
lake build results.ModularRankFiniteness
```

| Goal | Command |
| --- | --- |
| Check the [results index](results.lean) | `lake build results` |
| Check the [paper readers](papers.lean) | `lake build papers` |
| Check the [textbook readers](books.lean) | `lake build books` |
| Build the library, results, papers and books | `lake build` |

The [exhaustive rank-four census](papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Impl/Full.lean)
has a separate build target, `lake build papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Full`.

## Citation and contribution

Cite **Ce Shen, *CatLib*** with the Git revision used in your work.
See [CITATION.cff](CITATION.cff) for citation metadata and the [paper catalog](papers/README.md)
for the original mathematical sources.

To add a result or a source, see the [contribution guide](CONTRIBUTION.md),
[implementation principles](principles.md) and [standalone examples](Tests/).
