# CatLib

**Tensor categories, quantum groups, higher categories and topological quantum theory in Lean 4**

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-315B7D)](lean-toolchain)
[![Mathlib 4.35.0](https://img.shields.io/badge/Mathlib-4.35.0-366B60)](lakefile.toml)
[![EGNO direct result checks](https://img.shields.io/badge/EGNO%20direct%20checks-400%2F401-366B60)](books/Etingof_Tensor_Categories/Coverage.md)

CatLib develops **tensor categories and their applications** in Lean 4 on Mathlib.
Its proofs range from Tannaka reconstruction and Ocneanu rigidity to the Jones
index theorem and four-dimensional state sums.

The same library constructs **WZW modular categories in every simple Lie type**,
uses one of them to construct a **fusion category without a pivotal structure**,
and proves a **realizability criterion for modular data in arbitrary rank**.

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

### 01 · Tensor categories from reconstruction to the Drinfeld center

CatLib covers all nine chapters of Etingof, Gelaki, Nikshych and Ostrik’s
[*Tensor Categories*](books/Etingof_Tensor_Categories/Coverage.md).
The chapter readers check all **207 definitions** and locate the Lean proofs
of **398 of the 401 numbered results**, with two partial results and one withdrawal.

A fiber functor [reconstructs a Hopf algebra](results/Reconstruction.lean).
For finite braided tensor categories, [Shimizu’s theorem](CatLib/TensorCategory/Center/CoendPairing.lean)
identifies four notions of nondegeneracy, from the pairing on the coend to
triviality of the Müger center. The theory extends beyond semisimplicity to
[exact factorization in arbitrary characteristic](docs/MathematicalHighlights.md#exact-factorization).

### 02 · WZW categories in all simple Lie types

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

### 03 · Rigidity, rank bounds and exact realizations

[Ocneanu rigidity](results/OcneanuFiniteness.lean) gives finiteness for fixed fusion
rules. For complex modular tensor categories [a rank bound alone suffices](CatLib/FusionCategory/Finiteness/RankFiniteness.lean).
The proof uses a unit equation from Diophantine approximation.

Dimension gives a different kind of control. Prime-power dimension forces
nilpotence, and dimension $p^a q^b$ forces [solvability](docs/MathematicalHighlights.md#dimension-and-solvability)
for primes $p,q$.

In ranks two through five, complex fusion categories realize **exactly 39 multiplication
tables** up to relabeling. CatLib [constructs a unitary realization for each](CatLib/Classification/RankFive/Realizations.lean).

| Rank | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: |
| Distinct multiplication tables | 2 | 5 | 15 | 17 |
| [Largest fusion multiplicity](docs/MathematicalHighlights.md#fusion-rules-in-ranks-two-through-five) | 1 | 2 | 6 | 4 |

### 04 · Nonpivotal categories and the pivotal height hierarchy

The [Lin–Wang–Zheng construction](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md)
starts with the 35 simple classes of $W(\mathfrak{sp}_6,4)$. Condensation and a
Witt calculation produce a Drinfeld center whose unique pivotal structure has charge
$-1$. Any pivot on the underlying fusion category would force charge $+1$.

[Shen’s simultaneous realization theorem](papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean)
goes further. **Any finite set of pivotal heights, including infinity, occurs at a
common rank with isomorphic universal grading groups.** Height zero admits a spherical
structure. Infinite height rules out every pivot.
[Construction and sharp bounds](docs/MathematicalHighlights.md#pivotal-height)

### 05 · Morita equivalence, condensation and unitarity

**The Drinfeld center detects both [Morita equivalence](CatLib/FusionCategory/Center/MoritaCriterion.lean)
and [unitarizability](CatLib/FusionCategory/Unitarity/Morita.lean) for complex fusion categories.**
Every complex-linear tensor functor between unitary fusion categories admits a
[unique positive unitarizing family](docs/MathematicalHighlights.md#positive-normalization-of-tensor-functors).

Over an algebraically closed field of characteristic zero, transparent connected
étale algebras classify [dominant braided quotients and their maps](docs/MathematicalHighlights.md#braided-quotients-and-their-maps).
A [comparison with the complex numbers](docs/MathematicalHighlights.md#witt-groups-over-different-fields)
identifies both the ordinary and the slightly degenerate Witt groups across these fields.

### 06 · Modular data in both directions

The [Verlinde formula](docs/MathematicalHighlights.md#recovering-fusion-from-the-s-matrix)
recovers fusion multiplicities from $S$. In the reverse direction, CatLib assigns
a [finitely generated polynomial ideal](CatLib/Modular/DatumIdeal.lean) to a finite
modular datum $D$ with an integral row basis over an algebraically closed field.

$$
D\text{ admits a categorification}\quad\Longleftrightarrow\quad 1\notin I_D.
$$

The [construction](docs/MathematicalHighlights.md#modular-reconstruction) allows arbitrary
rank and fusion multiplicities. For group actions on the labels, CatLib tests
individual lifts, then multiplicativity, then compares the [coherence obstructions](docs/MathematicalHighlights.md#coherent-lifts-of-modular-symmetries)
of all splittings in one group

```math
H^3\!\left(G,\mathrm{Aut}_{\otimes}(\mathrm{Id}_{\mathcal C})\right).
```

### 07 · Braids, subfactors and surfaces

CatLib proves [linearity of braid groups](results/BraidGroups.lean) and separation
of braids by finite-type invariants. For inclusions of type $\mathrm{II}_1$ factors,
it proves the **[Jones index theorem](CatLib/OperatorAlgebra/Subfactor/IndexValues.lean)**,
including realizations of every value in the spectrum

```math
\lbrace 4\cos^2(\pi/n)\mid n=3,4,\ldots \rbrace\cup[4,\infty].
```

For modular categories the [surface Verlinde formula](docs/MathematicalHighlights.md#conformal-blocks-in-every-genus)
computes dimensions of conformal blocks in every genus.

### 08 · Graded extensions, fusion 2-categories and four-dimensional topology

[Maps into the Brauer–Picard space](docs/MathematicalHighlights.md#graded-extensions)
classify marked faithful extensions. [Gauging](docs/MathematicalHighlights.md#gauging-a-finite-symmetry)
gives a biequivalence on categories, functors and transformations.

Over an algebraically closed field of characteristic zero, the endomorphisms
of **any simple object** [reconstruct a connected finite semisimple 2-category](CatLib/TwoCategory/Reconstruction.lean).
The [pointed four-dimensional state sums](docs/MathematicalHighlights.md#four-dimensional-state-sums)
satisfy all three Pachner moves. For every finite group and normalized 4-cocycle
the [four-sphere value](CatLib/TwoCategory/StateSum/Pointed/Sphere.lean) is $Z_{G,\pi}(S^4)=1/\lvert G\rvert$.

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

The [separate GLN build](integrations/gln/README.md#reproduce) proves
[Frobenius divisibility](papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/WeightedProof.md)
for every complex fusion category. In particular, for each simple module over a
finite-dimensional semisimple complex quasi-Hopf algebra, the module dimension
[divides the algebra dimension](integrations/gln/Consequences.lean).
The arithmetic argument includes a [recovery theorem for asymptotic traces](docs/MathematicalHighlights.md#frobenius-spectra-from-asymptotic-traces).
For a finite spectrum, an error of order $o(R^n)$ leaves every coefficient at
modulus $R$ or above uniquely determined.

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
