# CatLib

**Tensor categories, quantum groups, higher categories and topological quantum theory in Lean 4**

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-315B7D)](lean-toolchain)
[![Mathlib 4.35.0](https://img.shields.io/badge/Mathlib-4.35.0-366B60)](lakefile.toml)
[![EGNO direct result checks](https://img.shields.io/badge/EGNO%20direct%20checks-400%2F401-366B60)](books/Etingof_Tensor_Categories/Coverage.md)

Can two complex fusion categories have the same rank and isomorphic universal grading groups
while one admits a spherical structure and the other admits **no pivotal structure at all**?

**Yes.** Pick any finite list of pivotal heights, including infinity. CatLib constructs
categories realizing all of them at a common rank with the same universal grading group
up to isomorphism. [Read the theorem](papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean)
or [follow the construction](#from-a-quantum-group-to-a-nonpivotal-fusion-category).

Built on Mathlib, CatLib connects quantum groups, fusion categories and higher Morita
theory through shared definitions. The same WZW models used to compute fusion rules
also supply the examples behind this theorem.

| [Theorem index](results/README.md) | [Paper catalog](papers/README.md) | [EGNO, chapter by chapter](books/Etingof_Tensor_Categories/Coverage.md#coverage-by-chapter) |
| --- | --- | --- |
| **56 subjects** with Lean declarations | **175 indexed papers** with Lean readers | **398 fully proved** of 401 numbered results, two partial and one withdrawn |

[Try CatLib](#try-catlib) · [Mathematical highlights](docs/MathematicalHighlights.md) · [Choose an import](docs/UsingCatLib.md) · [Verify the proofs](#proof-coverage-and-verification) · [Build](#build-catlib)

<!-- core-stats -->
| Core modules | Definitions | Theorems and lemmas | Lines of Lean code |
| ---: | ---: | ---: | ---: |
| **21,308** | **42,138** | **111,942** | **1,891,129** |

<details>
<summary>Inside the core library and the 23,949 Lean files in the repository</summary>

| Core directory | Modules | Core directory | Modules |
| --- | ---: | --- | ---: |
| [FusionCategory](CatLib/FusionCategory/) | 6,006 | [Models](CatLib/Models/) | 1,354 |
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

## From a quantum group to a nonpivotal fusion category

Start with **any simple Lie type and any nonnegative integral level**. These two
declarations work for the four classical series and all five exceptional types, including $E_8$.

```lean
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory

noncomputable section

example (g : DynkinType) (k : ℕ) : ModularTensorCategory ℂ (W g k) := inferInstance
example (g : DynkinType) (k : ℕ) : Weight g k ≃ SimpleClass (W g k) := (quantumModel g k).labels
```

The [quantum group construction of Wess–Zumino–Witten (WZW) categories](CatLib/Models/WZW/AllTypes.lean) identifies the simples with alcove
weights and computes duals, dimensions, twists, the normalized $S$-matrix and fusion
multiplicities. In type $A_2$ at level three, for example, the adjoint simple occurs
[exactly twice in its tensor square](Tests/WZWAllTypes.lean).

Now specialize to type $C_3$ at level four. In the [proof of Lin, Wang and Zheng’s construction](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md), two computations on the same category force opposite signs.

1. **Start with 35 simple objects.** In $W(\mathfrak{sp}_6,4)$, the nontrivial invertible
   simple $J$ has order two and trivial self-braiding. [Condense $\mathbf{1}\oplus J$](CatLib/Models/WZW/SymplecticFour/Local.lean)
   and call the category of local modules $\mathcal E$.
2. **Build a center.** For a suitable Galois automorphism $\gamma$, form
   $\mathcal D=(\mathcal E^\gamma)^{\boxtimes 3}\boxtimes\mathcal E^{\mathrm{rev}}$.
   The [Witt calculation](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Witt.lean)
   gives $[\mathcal D]=0$, so $\mathcal D$ is braided equivalent to $Z(\mathcal C)$
   for some fusion category $\mathcal C$.
3. **Force a contradiction.** The unique pivotal structure on $\mathcal D$ has
   [central charge $-1$](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md#the-symplectic-example).
   A pivot on $\mathcal C$ would induce [charge $+1$ on its center](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Obstruction.lean).
   Hence $\mathcal C$ has no pivot.

A [fourfold cover](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Quarter.lean)
then gives a pivotal category with no spherical structure. Shen's
[pivotal height hierarchy](papers/P20261216_Shen_PivotalHeight/README.md) extends this
distinction to every finite height and infinity. Height zero means a spherical
structure exists. Infinite height means no pivotal structure exists.

## When do matrices come from a category?

A modular category gives two matrices $S,T$. CatLib also proves a converse test in
**arbitrary rank**, with no multiplicity-free assumption. For a modular datum $D$
with an integral row basis over an algebraically closed field,

$$
D\text{ admits a categorification}\quad\Longleftrightarrow\quad I_D\ne (1).
$$

The [finitely generated ideal](CatLib/Modular/DatumIdeal.lean) uses associator and
braiding matrices and their inverses. A solution [reconstructs a category](docs/ModularLifts.md#recognition-by-matrix-equations)
with the prescribed twists and dimensions. The integral row basis fixes the fusion
multiplicities. For [raw matrices](CatLib/Modular/JointIdeal.lean), the criterion still
quantifies over multiplicities and duality and gives no uniform search bound.

How much information survives in the matrices? CatLib constructs [arbitrarily large finite families](CatLib/Modular/MignardSchauenburg.lean)
of pairwise braided-inequivalent twisted doubles with the same modular data. Even a
symmetry of a single pair of matrices presents two separate lifting problems.

| Question | What the proof checks |
| --- | --- |
| [Does a permutation of labels lift to a ribbon equivalence?](docs/ModularLifts.md#comparing-two-realizations) | A second polynomial ideal tests the tensor structure on the underlying linear equivalence. A nonempty fiber of lifts is a torsor for the label-fixing autoequivalences up to isomorphism. |
| [Do individual lifts form a coherent group action?](docs/ModularLifts.md#coherent-actions-on-a-fixed-category) | A group extension must split. Each splitting has a third-cohomology obstruction. For a fixed unobstructed splitting, second cohomology acts freely and transitively on the action classes. |

There is a [simpler test](CatLib/Modular/ActionCoprime.lean) for finite groups.
If the group order is coprime to both the order of the label-fixing kernel and the order
of the tensor automorphism group of the identity, **individual lifts suffice**.

## Research highlights

### What can you recover from a center?

Two complex fusion categories are [Morita equivalent](CatLib/FusionCategory/Center/MoritaCriterion.lean)
exactly when their Drinfeld centers are braided equivalent. A complex fusion category
[admits a unitary model exactly when its center does](CatLib/FusionCategory/Unitarity/Morita.lean).
To descend a unitary structure from the center, the proof realizes the original
category as modules over the canonical Lagrangian algebra.

* **Functors.** Every complex-linear tensor functor between unitary fusion categories
  [admits a unitary replacement](CatLib/FusionCategory/Unitarity/TensorFunctors.lean),
  with no equivalence hypothesis. The family of positive changes of basis
  that unitarizes it is [unique](CatLib/FusionCategory/Unitarity/PositiveNormalization.lean).
* **Condensation.** For a fixed braided fusion category over an algebraically closed
  field of characteristic zero, [dominant braided quotients correspond to transparent
  connected étale algebras](docs/CondensationChains.md#comparing-quotients-over-a-fixed-source).
  The correspondence includes the comparison maps. From a quotient $F:\mathcal C\to\mathcal D$
  to a weakly terminal quotient, there are exactly
  $\operatorname{FPdim}(\mathcal C)/\operatorname{FPdim}(\mathcal D)$ such maps.
* **Witt theory.** For every algebraically closed field $k$ of characteristic zero, the
  [field comparison](CatLib/FusionCategory/Witt/FieldRepresentatives.lean) identifies
  the Witt groups over $k$ and $\mathbb C$ while preserving fusion rules and matching twists under one identification
  of roots of unity. The comparison [extends to super-Witt groups](CatLib/FusionCategory/SuperWitt/FieldComparison.lean).

### How much can rank tell you?

Up to relabeling, complex fusion categories of ranks two through five realize
**exactly 39 multiplication tables**. Every table has a unitary realization.

| Rank | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: |
| Distinct multiplication tables | 2 | 5 | 15 | 17 |

The proof [excludes all other tables](CatLib/Classification/RankFive/Classification.lean)
in rank five and [constructs witnesses for all 39](CatLib/Classification/RankFive/Realizations.lean).
Different tensor categories can share one table. For prime modular categories in these
ranks, the [rank and the numbers of invertible and self-dual simples](results/LowRankFusionRings.lean)
determine the table.

In arbitrary rank, [Ocneanu rigidity](results/OcneanuFiniteness.lean) gives finiteness
for fixed fusion rules. For complex modular tensor categories,
[a rank bound alone suffices](CatLib/FusionCategory/Finiteness/RankFiniteness.lean).
The proof uses a unit equation from Diophantine approximation.

### Where else do these methods apply?

| Start with | Follow the proof to |
| --- | --- |
| [A finite braided tensor category](results/TensorCategories.lean) | [Shimizu’s four equivalent criteria](CatLib/TensorCategory/Center/CoendPairing.lean) relate the coend pairing, factorizability, weak factorizability and the Müger center, without assuming semisimplicity. |
| [Quantum groups](results/HopfAndQuantumGroups.lean) | [Highest weights and characters](CatLib/HopfAlgebra/Quantum/HighestWeight/RepresentationRing.lean) at generic parameters, then [tilting quotients and the full ADE list](docs/TensorCategoryComparisons.md) for positive-level $SU(2)$, including $E_7$ at 16 and $E_8$ at 28. |
| [A faithfully graded extension](results/FusionExtensions.lean) | [Pointed homotopy classes of maps into the Brauer–Picard space](CatLib/FusionCategory/Grading/ExtensionClassification.lean) classify extensions with a specified identification of the neutral component. |
| [A braided $G$-crossed fusion category](results/CategoricalSymmetry.lean) | [Gauging and de-equivariantization](CatLib/TensorCategory/Crossed/Gauging/Biequivalence.lean) as inverse operations up to coherent equivalence on objects, functors and transformations. |
| [A finite semisimple 2-category](CatLib/TwoCategory/Reconstruction.lean) | Reconstruction from the endomorphisms of a generator over an algebraically closed field of characteristic zero. In the connected case any simple object suffices. |
| [Four-dimensional state sums](CatLib/TwoCategory/StateSum.md) | All three Pachner moves for pointed models and the [four-sphere calculation](CatLib/TwoCategory/StateSum/Pointed/Sphere.lean) $Z_{G,\pi}(S^4)=1/\lvert G\rvert$ for every finite group and normalized 4-cocycle. |

### When a printed statement needs another hypothesis

The [EGNO audit](books/Etingof_Tensor_Categories/Coverage.md) tracks all 207 definitions
and 401 numbered results against the text and errata. Two examples show what a formal
comparison can uncover. The classification in [Proposition 8.11.2](books/Etingof_Tensor_Categories/Reading/Chapter08.lean#L778)
needs compatibility with the fiber functor. [Lemma 8.22.1](books/Etingof_Tensor_Categories/Reading/Chapter08.lean#L1328)
needs a nonzero object.

The same method can answer questions left in a paper. For two tensor subcategories of
a finite tensor category with trivial intersection, CatLib proves that the product of
a simple from each is simple and characterizes exact factorization by equality in the
dimension bound. See [Basak and Gelaki’s Questions 3.4 and 3.12](papers/P20220215_Basak_Gelaki_FiniteFactorizations/README.md).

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
