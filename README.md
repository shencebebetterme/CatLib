# CatLib

**Tensor category theory in Lean 4, built on Mathlib.**

CatLib spans all nine chapters of [EGNO’s *Tensor Categories*](#textbooks), the classification
of low-rank fusion rings, and four-dimensional topology. To our knowledge, it is the largest
formal library dedicated to tensor category theory, with [over 7,600 Lean modules](CatLib/).

| [Browse results →](results/README.md) | [Explore papers →](papers/README.md) |
| --- | --- |
| **48 subjects** organized by mathematical question. Find a theorem, inspect its hypotheses and import the proof. | **121 research papers** indexed by date, author and title. Follow a numbered result to Lean and see exactly what has been proved. |

[Try CatLib](#try-catlib) · [Read a textbook](#textbooks) · [Choose an import](docs/UsingCatLib.md) · [Build](#build-catlib) · [Contribute](CONTRIBUTION.md)

## Mathematical highlights

### Which fusion rules can actually occur?

A multiplication table can satisfy every fusion-ring axiom and still have no categorical realization.
For complex fusion categories of small rank, CatLib proves exactly how many Grothendieck rings
occur, up to isomorphism preserving the simple basis.

| Rank | Rings | What the classification tells us |
| ---: | ---: | --- |
| 2 | **2** | The nontrivial simple satisfies either $X^2 = 1$ or $X^2 = 1 + X$. [Pointed and Fibonacci](CatLib/Classification/RankTwo/MainTheorem.lean) |
| 3 | **5** | A single fusion coefficient of two identifies the even E₆ ring. [All five rings have unitary realizations](CatLib/Models/RankThree/UnitaryRealizations.lean). |
| 4 | **15** | Every categorifiable table has a pseudo-unitary realization. [Classification and sharp bounds](docs/papers/GrothendieckRings.md) |

### How much do the invariants determine?

- **Fix the fusion rules.** [Ocneanu rigidity](results/RigidityAndFiniteness.lean) rules out infinitesimal deformations up to gauge. [Ocneanu finiteness](results/OcneanuFiniteness.lean) gives only finitely many complex fusion categories up to linear tensor equivalence.
- **Fix only the rank.** For complex modular categories, even this suffices for [finitely many ribbon equivalence classes](results/ModularRankFiniteness.lean). The proof uses a [unit equation in a number field](vendor/SubspaceTheorems/README.md).
- **Vary the pivotal height.** For any finite list of [pivotal heights](https://hexagonmath.org/2612.02792v1), even one containing infinity, CatLib [constructs a family of fusion categories](papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean) realizing them all at a common rank with isomorphic universal grading groups.

There is also a sharp restriction on subcategory indices. For complex fusion categories,
[exactly seven Frobenius–Perron indices](results/FrobeniusDivisibility.lean) occur up to five.
The Fibonacci and even E₆ models realize the two nonintegral values.

$$
1,\quad 2,\quad 3,\quad \frac{5+\sqrt{5}}{2},\quad 4,\quad 3+\sqrt{3},\quad 5.
$$

### From Lie theory to fusion multiplicities

CatLib constructs [Wess–Zumino–Witten modular tensor categories](results/WZW.lean) for **every simple Lie type
at every nonnegative integral level**. The Verlinde formula computes the dimension of a morphism
space in the constructed category. For the adjoint simple $X$ in type $A_2$ at level 3, Lean proves

$$
\dim_{\mathbb C}\operatorname{Hom}(X, X \otimes X) = 2.
$$

[Check the calculation](Tests/WZWAllTypes.lean) · [SU(2)ₖ](results/SlTwo.lean) · [Pointed categories and twisted quantum doubles](results/PointedAndGroupTheoretical.lean) · [Tambara–Yamagami categories](results/TambaraYamagami.lean)

### From centers to four-manifold invariants

[Müger’s theorems](results/ModularCategories.lean) split off nondegenerate factors.
Over ℂ, [two fusion categories are Morita equivalent](results/CategoricalMoritaTheory.lean)
precisely when their centers are linearly braided equivalent.
[Anyon condensation](results/AnyonCondensation.lean) gives the unique completely anisotropic representative
of a [Witt class](results/Witt.lean). The [congruence subgroup theorem](results/IndicatorsAndCongruence.lean)
relates the kernel of the modular representation to the twist level.

One dimension higher, CatLib reconstructs [fusion 2-categories](results/FusionTwoCategories.lean) from generators
and develops [higher Morita theory](results/HigherMoritaTheory.lean) and [higher anyon condensation](results/HigherCondensation.lean).
The [four-dimensional state sum](results/FourDimensionalStateSums.lean) uses categorical 10j symbols.
For a finite gauge group $G$, the pointed theory is invariant under Pachner moves. The
[sphere calculation](CatLib/TwoCategory/StateSum/Pointed/Sphere.lean) gives $Z(S^4)=1/|G|$ for every twist.

## Try CatLib

**When must a fusion category be multiplicity-free?**

In a complex fusion category of rank three with rational global Frobenius–Perron dimension,
no simple object can appear twice in a tensor product of simples.
The proof combines three consequences of the [rank-three classification](results/LowRankFusionRings.lean).
Every multiplicity is at most two. If two occurs, the fusion ring must be even E₆.
That ring attains the sharp dimension bound $6+2\sqrt{3}$, contradicting rationality.

```lean
import CatLib.Classification.RankThree.Consequences
import Mathlib.NumberTheory.Real.Irrational

open CategoryTheory CatLib CatLib.RankThree

theorem multiplicityFree_of_rational_dimension
    {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 3)
    (q : ℚ) (dim : fusionGlobalFPDim (C := C) ℂ = q)
    (X Y Z : SimpleClass C) : fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 1 := by
  by_contra h
  have bound := fusionMultiplicity_le_two rank X Y Z
  have e6 := (exists_multiplicity_two_iff rank).mp ⟨X, Y, Z, by omega⟩
  have sharp := (category_sharp_global_dimension rank).2.mpr e6
  have irr : Irrational (Real.sqrt 3) := by
    simpa using (Nat.prime_three.irrational_sqrt)
  exact irr ⟨(q - 6) / 2, by push_cast; linarith⟩

#print axioms multiplicityFree_of_rational_dimension
```

Here `fusionMultiplicity ℂ X.rep Y.rep Z.rep` counts copies of $Z$ in $X \otimes Y$.
The last line asks Lean to report the axioms used by the entire proof, including the classification.
It reports `propext`, `Classical.choice` and `Quot.sound`.

### Run the proof

Install [Elan](https://github.com/leanprover/elan), then run the [example](Tests/Readme.lean).
The repository pins [Lean](lean-toolchain) and [Mathlib](lakefile.toml) to 4.35.0.

```sh
git clone https://github.com/shencebebetterme/CatLib.git
cd CatLib
lake exe cache get
lake build CatLib.Classification.RankThree.Consequences
lake env lean Tests/Readme.lean
```

## Textbooks

**All nine chapters of EGNO’s *Tensor Categories*** have Lean readers in printed order.
The [coverage register](books/Etingof_Tensor_Categories/Coverage.md#coverage-by-chapter) records
**398 of 401 numbered results fully proved**, [two partially proved](books/Etingof_Tensor_Categories/Coverage.md#remaining-proof-obligations)
and one withdrawn. All 207 numbered definitions have direct Lean checks.

| Book | Lean chapters | Proof coverage |
| --- | --- | --- |
| Etingof, Gelaki, Nikshych and Ostrik · *Tensor Categories* | [Chapters](books/Etingof_Tensor_Categories/Etingof_Tensor_Categories.lean) | [Results and errata](books/Etingof_Tensor_Categories/Coverage.md) |
| Bakalov and Kirillov · *Lectures on Tensor Categories and Modular Functors* | [Chapters](books/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.lean) | [Coverage review](books/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors/Coverage.md) |
| Kirillov · *An Introduction to Lie Groups and Lie Algebras* | [Chapters](books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.lean) | [Coverage review](books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Coverage.md) |

## Browse definitions and theorems

In the [results index](results/README.md), open a subject and hover over a name after `#check`
to see its hypotheses. Use **Go to Definition** to read the proof. The [paper catalog](papers/README.md)
keeps each source’s numbering, and the [thematic reading guide](docs/papers/README.md) connects
113 papers by research question.

Recent work includes [Frobenius divisibility and index spectra](results/FrobeniusDivisibility.lean),
[pivotal height](results/PivotalHeight.lean) and the [Morita class of the Fibonacci Hecke category](papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/README.md).

### Choose a subject import

Use `import CatLib` for the [full library](CatLib.lean) or a focused import such as
`import CatLib.Models.WZW`. The [import guide](docs/UsingCatLib.md) covers the category hierarchy,
module categories, concrete models and examples of typeclass inference.

## Build CatLib

| Goal | Command |
| --- | --- |
| Check one subject | `lake build results.ModularRankFiniteness` |
| Check the [results index](results.lean) | `lake build results` |
| Check the [paper readers](papers.lean) | `lake build papers` |
| Build the library, results, papers and [book readers](books.lean) | `lake build` |

The [exhaustive rank-four census](papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Impl/Full.lean)
has a separate build target.

```sh
lake build papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Full
```

To add a result or a source, see the [contribution guide](CONTRIBUTION.md),
[implementation principles](principles.md) and [standalone examples](Tests/).
