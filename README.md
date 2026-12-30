# CatLib

**Tensor categories, quantum groups, higher categories and topological quantum theory in Lean 4**

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-315B7D)](lean-toolchain)
[![Mathlib 4.35.0](https://img.shields.io/badge/Mathlib-4.35.0-366B60)](lakefile.toml)
[![EGNO direct result checks](https://img.shields.io/badge/EGNO%20direct%20checks-400%2F401-366B60)](books/Etingof_Tensor_Categories/Coverage.md)

CatLib is a Lean 4 research library for tensor categories, built on Mathlib.
It constructs **WZW modular categories for every simple Lie type and every nonnegative
integral level**, proves **a polynomial criterion for modular realizability in arbitrary
rank**, and develops the theory of fusion categories through higher Morita theory
and four-dimensional state sums.

The same definitions of tensor product, duality and braiding support the formalization of
[EGNO](books/Etingof_Tensor_Categories/Coverage.md), the construction of
[nonpivotal fusion categories](docs/MathematicalHighlights.md#the-nonpivotal-construction)
and the [realization of every pivotal height](docs/MathematicalHighlights.md#pivotal-height).

| [Theorem index](results/README.md) | [Paper catalog](papers/README.md) | [EGNO, chapter by chapter](books/Etingof_Tensor_Categories/Coverage.md#coverage-by-chapter) |
| --- | --- | --- |
| **56 subjects** with Lean declarations | **175 indexed papers** with Lean readers | **398 fully proved** of 401 numbered results, two partial and one withdrawn |

[Try CatLib](#try-catlib) · [Mathematical highlights](docs/MathematicalHighlights.md) · [Choose an import](docs/UsingCatLib.md) · [Verify the proofs](#proof-coverage-and-verification) · [Build](#build-catlib)

<!-- core-stats -->
| Core modules | Definitions | Theorems and lemmas | Lines of Lean code |
| ---: | ---: | ---: | ---: |
| **21,310** | **42,140** | **111,952** | **1,891,272** |

<details>
<summary>Inside the core library and the 23,951 Lean files in the repository</summary>

| Core directory | Modules | Core directory | Modules |
| --- | ---: | --- | ---: |
| [FusionCategory](CatLib/FusionCategory/) | 6,008 | [Models](CatLib/Models/) | 1,354 |
| [TensorCategory](CatLib/TensorCategory/) | 3,401 | [Modular](CatLib/Modular/) | 861 |
| [CategoryTheory](CatLib/CategoryTheory/) | 2,205 | [GroupTheory](CatLib/GroupTheory/) | 405 |
| [TwoCategory](CatLib/TwoCategory/) | 1,514 | [RepresentationTheory](CatLib/RepresentationTheory/) | 393 |
| [HopfAlgebra](CatLib/HopfAlgebra/) | 1,470 | [NumberTheory](CatLib/NumberTheory/) | 320 |
| [Classification](CatLib/Classification/) | 1,363 | [BraidGroup](CatLib/BraidGroup/) | 319 |

Core counts cover CatLib/ only. Definitions include abbreviations. The script counts
explicit declarations in source files and excludes blank and comment-only lines.
The repository total also includes readers, tests, scripts and vendored libraries.

</details>
<!-- /core-stats -->

## Flagship achievements

### 01 · Modular reconstruction in arbitrary rank

CatLib associates a **single finitely generated polynomial ideal** to each finite
modular datum $D$ with an integral row basis over an algebraically closed field.
It proves both directions of the [realization theorem](CatLib/Modular/DatumIdeal.lean).

$$
D\text{ admits a categorification}\quad\Longleftrightarrow\quad 1\notin I_D.
$$

A solution constructs a ribbon category with the prescribed dimensions, twists and
Hopf links. The proof allows arbitrary fusion multiplicities and recovers duality
from the equations. For raw matrices alone the multiplicities must also be chosen.
[Equations, reconstruction and scope](docs/MathematicalHighlights.md#modular-reconstruction)

### 02 · Coherent lifts of modular symmetries

A symmetry of the matrices can have several inequivalent categorical lifts. CatLib
first tests individual permutations by polynomial equations, then tests multiplication
by splitting a group extension. It compares the coherence obstructions of **all**
splittings in the same cohomology group

```math
H^3\!\left(G,\operatorname{Aut}_{\otimes}(\mathrm{Id}_{\mathcal C})\right).
```

For a finite group whose order is coprime to the orders of the label-fixing kernel
and the tensor automorphism group of the identity, [individual lifts already suffice](CatLib/Modular/ActionCoprime.lean)
for a coherent action. The kernel may be nonabelian.
[The lifting theorem](docs/MathematicalHighlights.md#coherent-lifts-of-modular-symmetries)

### 03 · Unitary structures on tensor functors

**Every complex-linear tensor functor between unitary fusion categories admits a
unique positive unitarizing family.** This includes functors that are neither full
nor essentially surjective. If the functor already preserves adjoints, the correction
is a natural automorphism. CatLib also [unitarizes whole diagrams](results/UnitaryCategories.lean)
with prescribed unitary structures at the vertices.
[Existence and uniqueness](docs/MathematicalHighlights.md#positive-normalization-of-tensor-functors)

### 04 · Condensation, centers and Witt groups

For a braided fusion category over an algebraically closed field of characteristic
zero, CatLib identifies the [category of dominant braided quotients](CatLib/FusionCategory/TransparentAlgebras.lean)
with transparent connected étale algebras. The correspondence recovers the **maps
between quotients** and gives [exact counts for their extensions](docs/MathematicalHighlights.md#braided-quotients-and-their-maps).

For complex fusion categories the Drinfeld center detects both [Morita equivalence](CatLib/FusionCategory/Center/MoritaCriterion.lean)
and [unitarizability](CatLib/FusionCategory/Unitarity/Morita.lean). A simultaneous
[field comparison](docs/MathematicalHighlights.md#witt-groups-over-different-fields)
identifies $W(k)$ with $W(\mathbb C)$ and $sW(k)$ with $sW(\mathbb C)$ for any
algebraically closed field $k$ of characteristic zero. It tracks fusion rules and
ribbon twists under a single identification of roots of unity.

### 05 · WZW categories in all simple Lie types

```lean
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory

noncomputable section

example (g : DynkinType) (k : ℕ) : ModularTensorCategory ℂ (W g k) := inferInstance
example (g : DynkinType) (k : ℕ) : Weight g k ≃ SimpleClass (W g k) := (quantumModel g k).labels
```

The [quantum group construction](CatLib/Models/WZW/AllTypes.lean) identifies the simples with alcove
weights and computes duals, dimensions, twists, the normalized $S$-matrix and fusion
multiplicities. In type $A_2$ at level three, for example, the adjoint simple occurs
[exactly twice in its tensor square](Tests/WZWAllTypes.lean).

For $SU(2)$ the [ADE classification](docs/TensorCategoryComparisons.md)
includes the exceptional module categories $E_7$ at level 16 and $E_8$ at level 28,
together with the connected étale algebra for $E_8$.

### 06 · Nonpivotal categories and the pivotal height hierarchy

The [Lin–Wang–Zheng construction](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md)
starts with the 35 simple classes of $W(\mathfrak{sp}_6,4)$. Condensation and a
Witt calculation produce a Drinfeld center whose unique pivotal structure has charge
$-1$. Any pivot on the underlying fusion category would force charge $+1$.

[Shen’s simultaneous realization theorem](papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean)
goes further. **Any finite set of pivotal heights, including infinity, occurs at a
common rank with isomorphic universal grading groups.** Height zero admits a spherical
structure. Infinite height rules out every pivot.
[Construction and sharp bounds](docs/MathematicalHighlights.md#pivotal-height)

### 07 · Rigidity, rank bounds and exact realizations

[Ocneanu rigidity](results/OcneanuFiniteness.lean) gives finiteness for fixed fusion
rules. For complex modular tensor categories [a rank bound alone suffices](CatLib/FusionCategory/Finiteness/RankFiniteness.lean).
The proof uses a unit equation from Diophantine approximation.

In ranks two through five, complex fusion categories realize **exactly 39 multiplication
tables** up to relabeling. CatLib [constructs a unitary realization for each](CatLib/Classification/RankFive/Realizations.lean).

| Rank | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: |
| Distinct multiplication tables | 2 | 5 | 15 | 17 |
| [Largest fusion multiplicity](docs/MathematicalHighlights.md#fusion-rules-in-ranks-two-through-five) | 1 | 2 | 6 | 4 |

### 08 · Finite tensor categories, higher categories and topology

| Theory | Theorem |
| --- | --- |
| [Finite braided tensor categories](CatLib/TensorCategory/Center/CoendPairing.lean) | Shimizu’s equivalences relate the coend pairing, factorizability, weak factorizability and the Müger center without assuming semisimplicity. |
| [Graded extensions](CatLib/FusionCategory/Grading/ExtensionClassification.lean) | Pointed homotopy classes of maps into the Brauer–Picard space classify faithful extensions with marked neutral component. |
| [Gauging](CatLib/TensorCategory/Crossed/Gauging/Biequivalence.lean) | Equivariantization and de-equivariantization form a biequivalence, including the action on functors and transformations. |
| [Semisimple 2-categories](CatLib/TwoCategory/Reconstruction.lean) | Over an algebraically closed field of characteristic zero, the endomorphisms of any simple object reconstruct a connected finite semisimple 2-category. |
| [Four-dimensional state sums](CatLib/TwoCategory/StateSum.md) | Pointed models satisfy all three Pachner moves. For any finite group and normalized 4-cocycle, [the four-sphere has value](CatLib/TwoCategory/StateSum/Pointed/Sphere.lean) $Z_{G,\pi}(S^4)=1/\lvert G\rvert$. |

## Research contributions and source corrections

The [EGNO audit](books/Etingof_Tensor_Categories/Coverage.md) tracks all 207 definitions
and 401 numbered results against the text and errata. Two examples show what a formal
comparison can uncover. The classification in [Proposition 8.11.2](books/Etingof_Tensor_Categories/Reading/Chapter08.lean#L778)
needs compatibility with the fiber functor. [Lemma 8.22.1](books/Etingof_Tensor_Categories/Reading/Chapter08.lean#L1328)
needs a nonzero object.

**CatLib answers both [Questions 3.4 and 3.12 of Basak and Gelaki](papers/P20220215_Basak_Gelaki_FiniteFactorizations/README.md).**
For two tensor subcategories of a finite tensor category over an algebraically closed
field, trivial intersection forces the product of a simple from each to be simple.
Equality in the Frobenius–Perron dimension bound then characterizes
[exact factorization](docs/MathematicalHighlights.md#exact-factorization).

The arithmetic work on Frobenius divisibility includes a
[recovery theorem for asymptotic traces](docs/MathematicalHighlights.md#frobenius-spectra-from-asymptotic-traces).
For a finite spectrum, an error of order $o(R^n)$ leaves every coefficient at
modulus $R$ or above uniquely determined. The [paper guide](papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/README.md)
separates these proofs from the geometric inputs to the general reduction.

## Try CatLib

After [installation](#build-catlib), save any one Lean block on this page as `Example.lean`.
From the repository root, build its imports and check the file.

```sh
lake build CatLib.Models.WZW CatLib.Modular.DatumIdeal CatLib.TwoCategory.Reconstruction
lake env lean Example.lean
```

### Inspect the realizability criterion

Ask Lean for the exact hypotheses and the axioms used by the proof.

```lean
import CatLib.Modular.DatumIdeal

open CatLib

#check ModularDatum.realizationIdeal_fg
#check ModularDatum.realizable_iff_proper
#print axioms ModularDatum.realizable_iff_proper
```

The last command reports the complete axiom dependencies of this theorem.

```text
'CatLib.ModularDatum.realizable_iff_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Reconstruct a finite semisimple 2-category

Compare the existential statement with the connected case, where you can supply any
simple object yourself.

```lean
module
import CatLib.TwoCategory.Reconstruction

open CategoryTheory CatLib CatLib.TwoCategory

#check Comparison.exists_reconstruction
#check Comparison.reconstructionAtSimple
```

### Prove a corollary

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

- **EGNO.** 400 of 401 numbered results have direct Lean checks. Of those, 398 are fully
  proved and two are partial. The [remaining obligations](books/Etingof_Tensor_Categories/Coverage.md#remaining-proof-obligations)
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
- **Provenance.** The [quantum-topology source register](LICENSES/quantum-topology/README.md)
  links adapted proofs to the original results and licenses. The [function-field integration](integrations/gln/README.md)
  documents the optional arithmetic build for Frobenius divisibility.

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
