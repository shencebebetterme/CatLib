# Mathematical highlights of CatLib

[Project overview](../README.md) · [Theorems by topic](../results/README.md) · [Paper catalog](../papers/README.md) · [Using CatLib](UsingCatLib.md)

**A fusion category with no pivotal structure.** Start with the 35 simple
classes of the [WZW category](#from-lie-theory-to-fusion-multiplicities)
$W(\mathfrak{sp}_6,4)$. Condense an algebra of dimension two and combine
the local module category with three copies of a Galois conjugate, reversing
the braiding on the original factor. [Witt theory](#condensation-and-the-witt-group)
shows that the product is a Drinfeld center. Its charge is $-1$, while
a pivot on the underlying fusion category would force $+1$.
The [Lin–Wang–Zheng construction](#the-nonpivotal-construction) brings
quantum groups, Morita theory and explicit Gauss sums into a single proof.

| Theory | Selected results |
| --- | --- |
| [Tensor categories](#tensor-categories-and-hopf-algebras) | [Tannaka reconstruction](#reconstruction-from-fiber-functors) · [Shimizu’s equivalences](#nondegeneracy-beyond-semisimplicity) · [Exact factorization](#exact-factorization) |
| [Quantum groups](#quantum-groups-and-module-categories) | [WZW in all simple Lie types](#from-lie-theory-to-fusion-multiplicities) · [ADE classification](#exceptional-module-categories) |
| [Fusion categories](#fusion-categories) | [Ocneanu rigidity](#ocneanu-rigidity-and-finiteness) · [Solvability](#dimension-and-solvability) · [Small indices](#the-seven-small-indices) · [Fusion rules through rank five](#fusion-rules-in-ranks-two-through-five) |
| [Pivotal structures](#pivotal-structures) | [Nonpivotal categories](#the-nonpivotal-construction) · [Simultaneous realization of heights](#pivotal-height) |
| [Morita theory](#morita-theory-and-unitarity) | [Centers](#the-drinfeld-center-and-morita-equivalence) · [Witt groups](#witt-groups-over-different-fields) · [Braided quotients](#braided-quotients-and-their-maps) · [Unitary tensor functors](#positive-normalization-of-tensor-functors) |
| [Modular tensor categories](#modular-tensor-categories) | [Verlinde formula](#recovering-fusion-from-the-s-matrix) · [Congruence theorem](#indicators-and-the-congruence-subgroup-theorem) · [Rank-finiteness](#modular-rank-finiteness) · [Realizability](#modular-reconstruction) |
| [Symmetry](#symmetry-and-extensions) | [Coherent lifts](#coherent-lifts-of-modular-symmetries) · [Graded extensions](#graded-extensions) · [Gauging](#gauging-a-finite-symmetry) |
| [Braids, subfactors and surfaces](#braids-subfactors-and-surfaces) | [Braid group linearity](#faithful-representations-of-braid-groups) · [Jones index spectrum](#the-jones-index-theorem) · [Surface dimensions](#conformal-blocks-in-every-genus) |
| [Fusion 2-categories](#fusion-2-categories) | [Reconstruction](#reconstruction-from-a-generator) · [Braiding obstruction](#the-loop-obstruction-to-braiding) · [Higher Morita theory](#higher-morita-theory-and-anyon-condensation) · [Four-dimensional state sums](#four-dimensional-state-sums) |

The statements use complex coefficients unless a field is specified. The linked
declarations give precise hypotheses. The [worked Lean example](#try-catlib)
deduces multiplicity-freeness in rank three from rationality of the global Frobenius–Perron dimension.

## Tensor categories and Hopf algebras

The [chapter readers for *Tensor Categories*](../books/Etingof_Tensor_Categories/Coverage.md)
follow Etingof, Gelaki, Nikshych and Ostrik from monoidal coherence through
finite tensor categories, module categories, braided categories and tensor
categories in positive characteristic. They check all 207 definitions. Of 401
numbered results, 398 have full proofs, two have partial proofs and one was withdrawn.

### Reconstruction from fiber functors

A fiber functor remembers the vector space underlying each object. Natural
endomorphisms of the functor act simultaneously on all those spaces. The tensor
constraint determines how an endomorphism acts on a tensor product, giving the
coproduct of the reconstructed algebra. Duality supplies the antipode.

The [reconstruction theorems](../results/Reconstruction.lean) recover a finite
Hopf algebra from endomorphisms and give a coend construction for comodules.
For a quasi-fiber functor the associativity constraint enters the reconstructed
quasi-Hopf algebra. The [rigidity criterion](../CatLib/TensorCategory/Reconstruction/Quasi/RigidityCriterion.lean)
relates duals in its representation category to the existence of a quasi-antipode.

In the other direction, [Kac–Zhu](../books/Etingof_Tensor_Categories/Reading/Chapter09.lean#L1652)
identifies every Hopf algebra of prime dimension $p$ over an algebraically closed
field of characteristic zero with the group algebra of the cyclic group of order $p$.

### Nondegeneracy beyond semisimplicity

In a finite braided tensor category the coend collects the objects
$X^\vee\otimes X$ into a single object with a canonical Hopf pairing. The
[proof of Shimizu’s theorem](../CatLib/TensorCategory/Center/CoendPairing.lean)
shows that the following four conditions are equivalent.

1. The pairing identifies the coend with its dual.
2. The factorization functor from the Deligne product of the category and its reverse to the Drinfeld center is an equivalence.
3. The pairing induces a bijection from maps out of the unit into the coend to maps from the coend to the unit.
4. The Müger center is trivial.

These equivalences hold even when some objects are not direct sums of simples. In the ribbon fusion case, the [matrix formulation](#modular-tensor-categories)
uses traces of double braidings.

### Exact factorization

Let $\mathcal A,\mathcal B$ be tensor subcategories of a finite tensor category
$\mathcal C$ over an algebraically closed field of arbitrary characteristic.
Assume $\mathcal A\cap\mathcal B=\mathrm{Vec}$. For simple $X\in\mathcal A$ and
$Y\in\mathcal B$, the product $X\otimes Y$ is simple. Moreover,

$$
\mathrm{FPdim}(\mathcal A)\mathrm{FPdim}(\mathcal B)
\leq\mathrm{FPdim}(\mathcal C),
$$

with equality exactly for an exact factorization. These are CatLib's affirmative
answers to [Basak and Gelaki’s Questions 3.4 and 3.12](../papers/P20220215_Basak_Gelaki_FiniteFactorizations/README.md).

The nonsemisimple case requires control of subquotients. For a fixed object $Z$
the proof [minimizes a ratio of dimensions](../CatLib/TensorCategory/Factorization/PairMinimum.lean)
over nonzero projectives $P$ and $Q$ on the two sides. Additivity reduces the
minimum to finitely many indecomposable pairs. The resulting
[quotient argument](../CatLib/TensorCategory/Factorization/OrbitQuotient.lean)
is available even before imposing trivial intersection.

## Quantum groups and module categories

### From Lie theory to fusion multiplicities

CatLib constructs [Wess–Zumino–Witten categories](../CatLib/Modular/WZW/README.md) by quantum
groups for **all four classical series and all five exceptional Lie types**, at every
nonnegative integral level. The [comparison theorems](../results/WZW.lean) identify the simple
objects with alcove weights and recover their dimensions, twists, duals, normalized
S-matrix and fusion multiplicities.

**An example with multiplicity.** In type $A_2$ at level 3, let $X$ be the adjoint simple.
The [Lean calculation](../Tests/WZWAllTypes.lean) evaluates a Verlinde coefficient and turns
the result into a statement about the constructed category.

$$
\dim_{\mathbb C}\mathrm{Hom}(X,X\otimes X)=2.
$$

**The entire $\mathrm{SU}(2)_k$ family.** Label the simples by $0,\ldots,k$.
The [tensor product theorem](../results/SlTwo.lean) says that $V_c$ occurs once in
$V_a\otimes V_b$ precisely when

$$
|a-b|\le c\le\min(a+b,2k-a-b),\qquad a+b+c\equiv0\pmod 2.
$$

All other multiplicities vanish. At level two this gives the Ising rule
$V_1\otimes V_1\simeq V_0\oplus V_2$. At level three, the even sector has Fibonacci
fusion $V_2\otimes V_2\simeq V_0\oplus V_2$. The construction also proves the
[quantum 6j pentagon and hexagon](../CatLib/Models/SlTwo/RacahPentagon.lean) and supplies
a [unitary realization](../CatLib/Models/SlTwo/SU2.lean).

### Exceptional module categories

At positive level $k$, the action of spin one-half on a nonzero indecomposable
finite semisimple module category for the complex $\mathrm{SU}(2)_k$ recoupling
model gives an ADE graph of Coxeter number $k+2$. The
[classification](../CatLib/Models/SlTwo/ModuleClassification.lean) realizes every
such graph and proves that its unrooted isomorphism class determines the module
category up to equivalence. **At fixed level the rank alone suffices.**

The [exceptional cases](TensorCategoryComparisons.md#su2-module-categories-and-algebras)
distinguish module categories from connected étale algebras. The $E_7$ graph
at level 16 comes from a [noncommutative separable algebra](../CatLib/Models/SlTwo/E7Extension.lean)
on weights 0, 8 and 16. At level 28 the $E_8$ algebra on weights 0, 10, 18 and 28
is connected étale. Its [associativity proof](../CatLib/Models/SlTwo/E8Associativity.lean)
reduces the equations to the fusion channels supported on those four weights.

## Fusion categories

### Ocneanu rigidity and finiteness

Fix a finite based ring. **Ocneanu finiteness** says that only finitely many complex
fusion categories realize it, up to linear tensor equivalence. The proof passes through
three different descriptions of the same associator.

1. **Matrices.** Choose bases of the [fusion spaces](../results/FusionSpaces.lean).
   The associator becomes a family of invertible F-matrices satisfying the matrix pentagon.
   Changes of basis act by a product of general linear groups, including for multiplicities greater than one.
2. **Cohomology.** An infinitesimal deformation of the associator gives a cocycle.
   Infinitesimal changes of basis give coboundaries. [Ocneanu rigidity](../results/DavydovYetter.lean)
   follows from vanishing of positive-degree Davydov–Yetter cohomology.
3. **Geometry.** Rigidity makes each [fusion orbit open](../CatLib/FusionCategory/Finiteness/OpenGauge.lean)
   in the associator variety. The [finiteness proof](../results/OcneanuFiniteness.lean) passes from
   these orbits to actual tensor equivalence classes and forgets the chosen numbering of simples.

The same development gives finiteness results for [tensor functors](../CatLib/FusionCategory/Finiteness/TensorFunctors.lean),
[fiber functors](../CatLib/FusionCategory/Finiteness/FiberFunctors.lean) and
[indecomposable semisimple module categories](../CatLib/FusionCategory/Finiteness/ModuleCategories.lean).

### Dimension and solvability

Write $d_i=\mathrm{FPdim}(X_i)$ for the positive dimension character and
$\mathrm{FPdim}(\mathcal C)=\sum_i d_i^2$. A single number can determine a grading,
force every simple to be invertible, or restrict the entire category to a short list.

| Hypothesis | Conclusion |
| --- | --- |
| $\mathrm{FPdim}(\mathcal C)=p$ for a prime $p$ | Every simple is invertible. The category is [pointed](../results/DimensionAndSolvability.lean). |
| $\mathrm{FPdim}(\mathcal C)=p^2$ | For odd $p$ the category is pointed. At $p=2$ the [nonpointed case](../CatLib/FusionCategory/Grading/DimensionFourIsing.lean) is tensor equivalent to an Ising-type Tambara–Yamagami category. |
| $\mathrm{FPdim}(\mathcal C)=p^n$ | The category is [nilpotent](../CatLib/FusionCategory/Grading/PrimePowerNilpotence.lean). A nontrivial prime power gives a faithful prime-order grading. |
| $\mathrm{FPdim}(\mathcal C)=p^a q^b$ for primes $p,q$ | The [categorical Burnside theorem](../CatLib/FusionCategory/Grading/CategoricalBurnside.lean) gives solvability. |
| Rank below 60 and no nontrivial invertible objects in the Drinfeld center | The [universal grading group is trivial](../CatLib/FusionCategory/Grading/SmallRank.lean). |

The last result uses a different argument. An invertible object of the center can encode
a character of the universal grading group. If all such objects are trivial, the group is
[perfect](../CatLib/FusionCategory/Grading/TrivialOfCenter.lean). Its order is at most the rank,
and every group of order below 60 is solvable. A perfect solvable group is trivial.

### Fusion rules in ranks two through five

Choose representatives $X_i$ for the simple objects of a fusion category $\mathcal C$.
The **rank** is the number of simple classes. The **fusion rules** are the integers

$$
N_{ij}^{k} = \dim_{\mathbb C}\mathrm{Hom}(X_k,X_i\otimes X_j),
\qquad
[X_i][X_j] = \sum_k N_{ij}^{k}[X_k].
$$

They record the multiplication in the [Grothendieck ring](../results/GrothendieckRingsAndDimensions.lean)
with its distinguished basis. CatLib proves that the following lists are exhaustive up to
isomorphism preserving that basis.

| Rank | Possible rings | Largest fusion coefficient | Largest global Frobenius–Perron dimension |
| ---: | ---: | ---: | ---: |
| [2](../CatLib/Classification/RankTwo/MainTheorem.lean) | **2** | $1$ | $(5+\sqrt{5})/2$ |
| [3](../CatLib/Classification/RankThree/Consequences.lean) | **5** | $2$ | $6+2\sqrt{3}$ |
| [4](../papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Impl/Classification.lean) | **15** | $6$ | $24+12\sqrt{3}$ |
| [5](../CatLib/Classification/RankFive/Classification.lean) | **17** | $4$ | $48+24\sqrt{3}$ |

The [combined theorem](../CatLib/Classification/RankFive/Realizations.lean)
identifies the quotient by relabeling with a set of **39 tables**. Each entry has a
unitary realization. The count identifies categories with the same fusion rules even when their associators differ.

**Rank two.** Every rule $X^2=1+nX$ with $n$ a nonnegative integer defines an associative based ring.
Only $n=0$ and $n=1$ occur in a complex fusion category. The [pointed and Fibonacci models](../CatLib/Models/RankTwo/Realizations.lean)
realize both. For example, $X^2=1+2X$ passes the [fusion-ring axioms](../CatLib/Models/RankTwo/Tables.lean)
but cannot be the fusion rule of such a category.

**Rank three.** The global Frobenius–Perron dimension determines the based ring.
A single coefficient of two forces the even E₆ ring, which also attains the dimension bound.
CatLib gives [unitary realizations of all five rings](../CatLib/Models/RankThree/UnitaryRealizations.lean).
The [worked proof](#try-catlib) below turns the two equality cases into a multiplicity theorem.

**Rank four.** A single near-group ring attains both rank-four bounds. Its three invertible
simples form a cyclic group generated by $g$, and the remaining simple $X$ satisfies
$X^2=1+g+g^2+6X$. Every categorifiable rank-four table has a pseudo-unitary realization.
The [exhaustive census](../docs/papers/GrothendieckRings.md) has a separate build target.

**Rank five.** The largest fusion multiplicity drops from six to four.
The two near-group tables with four invertible classes attain four, one for the
cyclic group and one for the Klein group. A different table, the Izumi
equivariantization, [uniquely attains the dimension bound](../CatLib/Classification/RankFive/Classification.lean).
The proof separates the weakly integral case and uses the degree of the
Frobenius–Perron dimension field to treat the remaining cases.

**Prime modular categories of ranks two through five.** Over ℂ the rank, the number
of invertible simples and the number of self-dual simples together determine
the [based Grothendieck ring](../CatLib/Classification/Modular/Grothendieck.lean).
All [twelve possibilities](../CatLib/Classification/Modular/WZW.lean) occur.
For example, the five integral weights of $A_2$ at level four form a
[prime modular subcategory](../CatLib/Models/WZW/SpecialLinearThree/Adjoint.lean).
Its [multiplication table](../CatLib/Models/WZW/SpecialLinearThree/IntegralRows.lean)
is computed by following the vector representation and its dual through the full
fifteen-weight alcove.

The [rank-six reader](../results/LowRankFusionRings.lean) distinguishes restrictions
on fusion subrings from counts in the 61-entry catalog. The catalog counts alone
do not establish exhaustiveness.

### Two families with explicit classification theorems

**Pointed fusion categories.** Label the simple objects by a finite group $G$.
The tensor product multiplies the labels, and the associator on three simple lines
is a scalar $\omega(g,h,k)$. The pentagon becomes the 3-cocycle equation.
[CatLib recovers the graded presentation](../results/PointedAndGroupTheoretical.lean) from an
arbitrary pointed fusion category. Two presentations are tensor equivalent precisely when
a group isomorphism identifies their classes in $H^3(G,\mathbb C^\times)$.

**Tambara–Yamagami categories.** Add one simple $M$ to a group of lines $L_a$ and require

$$
L_a\otimes L_b\simeq L_{a+b},\qquad
L_a\otimes M\simeq M\simeq M\otimes L_a,\qquad
M\otimes M\simeq\bigoplus_{a\in A}L_a.
$$

The [classification theorem](../results/TambaraYamagami.lean) forces $A$ to be abelian.
A nondegenerate symmetric bicharacter $\chi$ and a scalar $\tau$ with
$|A|\tau^2=1$ determine the associator. Its largest block is the Fourier matrix
$(\tau\chi(a,b)^{-1})_{a,b\in A}$. Tensor equivalence amounts to an isometry of
bicharacters and equality of the scalars. At $A=\mathbb Z/2$, the positive choice of
$\tau$ recovers the [Ising associator](../CatLib/Models/Ising/TambaraYamagami.lean).

### The seven small indices

For a fusion subcategory $\mathcal D\subseteq\mathcal C$, consider the index
$[\mathcal C:\mathcal D]=\mathrm{FPdim}(\mathcal C)/\mathrm{FPdim}(\mathcal D)$.
The [categorical Lagrange theorem](../results/RigidityAndFiniteness.lean) makes it an algebraic integer.
A proper subcategory has index at least two.

**Exactly seven values occur up to five.** The [classification and realizations](../CatLib/FusionCategory/Frobenius/IndexExamples.lean)
give both directions.

$$
1,\quad 2,\quad 3,\quad \frac{5+\sqrt{5}}{2},\quad 4,\quad 3+\sqrt{3},\quad 5.
$$

The first irrational value is the dimension of the Fibonacci category. The second is the
index of the invertible simples in the even E₆ category. For inclusions of connected Frobenius algebras,
a [different index theorem](../CatLib/FusionCategory/Frobenius/FrobeniusIndex.lean) puts every
dimension ratio below four in the discrete series $4\cos^2(\pi/n)$ for integers $n\geq 3$.

The [Frobenius divisibility reader](../results/FrobeniusDivisibility.lean) also covers local
masses and the well-ordering of index values. The [proof guide](../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/README.md)
describes the reference hypotheses and links to the separate
[arithmetic proof](../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/WeightedProof.md) of general divisibility.

### Frobenius spectra from asymptotic traces

In the arithmetic part of the divisibility project, two coefficient realizations can
live on spaces of different dimensions. CatLib compares their spectra using only
traces. For invertible complex endomorphisms of finite-dimensional spaces, suppose
that for every $n>0$,

$$
\mathrm{tr}(S^n)-\mathrm{tr}(T^n)
=\mathrm{tr}(U^n)-\mathrm{tr}(V^n).
$$

Then the eigenvalue multisets of $S$ and $V$ together equal those of $U$ and $T$
together. [Separate the two terms by weights](../CatLib/FusionCategory/Frobenius/AlternatingRoots.lean)
and one recovers the individual characteristic polynomials. Invertibility matters
because all positive moments miss the eigenvalue zero.

The [asymptotic theorem](../CatLib/FusionCategory/Frobenius/MomentError.lean)
allows errors. For a finite set of distinct complex numbers and $R>0$,

$$
\sum_z a_z z^n=o(R^n)\quad\Longrightarrow\quad
a_z=0\quad\text{whenever }|z|\ge R.
$$

Shift the moments by finitely many integers. Linear combinations of those shifts
insert any polynomial in $z$ into the sum. Lagrange interpolation isolates a single
eigenvalue, even on the boundary $|z|=R$. This lets the [rigidity argument](../CatLib/FusionCategory/Frobenius/SimpleWeights.lean)
compare leading weights without knowing the entire error term. The
[arithmetic guide](../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Arithmetic.md)
derives configuration integrality and the first braid splitting result.
The [full proof](../integrations/gln/FrobeniusDivisibility.lean) uses the same
arithmetic action to establish compatible periods and boundary detection.

## Pivotal structures

### Pivotal height

A pivotal structure identifies the identity functor with the double dual, compatibly
with tensor products. It is spherical when the left and right traces agree.
The [Lin–Wang–Zheng formalization](../papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md)
constructs a fusion category with no pivotal structure and a pivotal fusion category
with no spherical structure.

[Shen’s pivotal height](https://hexagonmath.org/2612.02792v2) distinguishes the intermediate
possibilities. Height zero means sphericality is possible. Infinite height means no pivot
exists. At a finite height $r$, the [least possible order of the slope](../results/PivotalHeight.lean),
which compares left and right dimensions, is exactly $2^r$.

For a positive integer $N$, the [root-cover formula](../CatLib/FusionCategory/Sphericalization/RootFormula.lean) is

```math
h(\mathcal C_N)=\min\lbrace h(\mathcal C),v_2(N) \rbrace.
```

Start with a nonpivotal category and take $N=1,2,4,8,\ldots$. The resulting categories
have heights $0,1,2,3,\ldots$. Even fixing the rank and universal grading group together
cannot recover this invariant. The [simultaneous realization theorem](../papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean)
realizes any finite list of heights, including infinity, at a common rank with isomorphic
universal grading groups.

**Rank bounds.** At positive finite height $r$, each component of a
faithful grading has [at least two simple classes](../CatLib/FusionCategory/Grading/SlopeRank.lean).
This gives a lower bound of $2^{r+1}$. Direct Ising gluing reaches
[rank 24 at height one](../papers/P20261216_Shen_PivotalHeight/Impl/Existence.lean),
the minimum within that construction. With the two symplectic factors fixed and a
pointed third factor, the [construction](../papers/P20261216_Shen_PivotalHeight/Impl/SmallRanks.lean) attains rank $24\cdot 2^r$
for every $r\geq 0$. All $2^r$ pivots have slope order $2^r$.

### The nonpivotal construction

The [Lin–Wang–Zheng example](../papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md) combines [WZW realization](#from-lie-theory-to-fusion-multiplicities), [condensation](#condensation-and-the-witt-group) and Galois conjugation.
Start with $\mathcal S=W(\mathfrak{sp}_6,4)$, a WZW category with 35 simple classes.
Its nontrivial invertible simple $J$ satisfies $J^2=1$ and has trivial self-braiding.
Condense the [algebra](../CatLib/Models/WZW/SymplecticFour/Local.lean) $\mathbf 1\oplus J$
and call the local category $\mathcal E$.

For a suitable Galois automorphism $\gamma$, the construction forms

$$
\mathcal D=(\mathcal E^\gamma)^{\boxtimes 3}\boxtimes\mathcal E^{\mathrm{rev}}.
$$

Two calculations give different pieces of information about $\mathcal D$.

1. The [Ising Witt identities](../papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Witt.lean)
   give $[\mathcal D]=0$. Thus $\mathcal D$ is the braided center of some fusion category $\mathcal C$.
2. The [Gauss sum calculation](../papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md#the-symplectic-example)
   gives charge $-1$ for the unique pivotal structure on $\mathcal D$.
   A pivot on $\mathcal C$ would induce a structure of charge $+1$ on the center.

Consequently $\mathcal C$ has **no pivotal structure**. The [center obstruction](../papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Obstruction.lean)
uses the charge of an induced pivotal structure, including the nonspherical case.
Applying the [fourfold cover](../papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Quarter.lean)
then gives a pivotal category of four times the rank that admits no spherical structure.

## Morita theory and unitarity

### The Drinfeld center and Morita equivalence

An object of $Z(\mathcal C)$ is an object of $\mathcal C$ together with a coherent way
to move past every other object. Forgetting this half-braiding gives a functor $U$.
CatLib constructs its [right adjoint](../CatLib/FusionCategory/Center/Induction.lean) $I$ and computes

```math
U I(V)\simeq\bigoplus_{i\in\mathrm{Irr}(\mathcal C)} X_i\otimes V\otimes X_i^*.
```

For example, the endomorphism space of $I(\mathbf 1)$ has dimension equal to the rank
of $\mathcal C$. With the twist induced by a spherical structure, every simple constituent
of this object has twist one. These [induction formulas](../results/CenterInduction.lean)
constrain the possible decomposition of the induced unit before one knows the whole center.

The center is [nondegenerate and braided](../results/ModularCategories.lean), with
$\mathrm{FPdim}(Z(\mathcal C))=\mathrm{FPdim}(\mathcal C)^2$.
A spherical structure on $\mathcal C$ makes the center modular. Moreover, the
[Morita criterion](../CatLib/FusionCategory/Center/MoritaCriterion.lean) identifies precisely
what the braided center remembers.

$$
\mathcal C\simeq_{\mathrm{Morita}}\mathcal D
\quad\Longleftrightarrow\quad
Z(\mathcal C)\simeq_{\mathrm{br}}Z(\mathcal D).
$$

For a concrete application, the [Fibonacci Hecke category of type A₃](../papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/README.md)
development counts **eleven indecomposable module classes and seven tensor classes**
under the paper’s realization hypotheses. It also constructs the braided equivalence
of the two centers in the comparison theorem.

**Finite groups give another source of MTCs.** For a finite group $G$ and a 3-cocycle
$\omega$, CatLib constructs the [twisted quantum double](../CatLib/Models/GradedVec/TwistedDouble.lean)
and a braided equivalence between its finite-dimensional right modules and
$Z(\mathrm{Vec}_G^\omega)$. Its [simple modules](../results/PointedAndGroupTheoretical.lean)
are indexed by a conjugacy class and an irreducible projective representation of the
centralizer of a representative. Both center Gauss sums equal $|G|$.

### Centralizers and the Müger decomposition

Let $\mathcal D'$ consist of the objects of a braided fusion category $\mathcal C$
whose double braiding with every object of $\mathcal D$ is the identity.
Taking $\mathcal D=\mathcal C$ gives the Müger center $\mathcal C'$.

| Theorem | Conclusion |
| --- | --- |
| [Centralizer dimension formula](../CatLib/FusionCategory/Dimension/CentralizerFormula.lean) | $\mathrm{FPdim}(\mathcal D)\mathrm{FPdim}(\mathcal D')=\mathrm{FPdim}(\mathcal C)\mathrm{FPdim}(\mathcal D\cap\mathcal C')$ |
| [Double centralizer](../results/ModularCategories.lean) | $\mathcal D''$ is generated by $\mathcal D$ and $\mathcal C'$. For nondegenerate $\mathcal C$, this gives $\mathcal D''=\mathcal D$. |
| [Müger decomposition](../CatLib/FusionCategory/MugerDecomposition.lean) | If $\mathcal D$ is nondegenerate, tensor multiplication gives a braided equivalence $\mathcal D\boxtimes\mathcal D'\simeq\mathcal C$. |
| [Modularity criterion](../CatLib/Modular/MugerCriterion.lean) | For a ribbon fusion category, $S$ is invertible exactly when every transparent object is a sum of units. |

Apply the decomposition to the positive and negative lifts of a nondegenerate braided
category into its own center. CatLib obtains the [factorization](../CatLib/FusionCategory/Center/DeligneFactorization.lean)
$Z(\mathcal C)\simeq\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$, where the second factor
has the reverse braiding.

### Condensation and the Witt group

Let $A$ be a connected étale algebra in a nondegenerate braided fusion category
$\mathcal C$. All right modules form $\mathcal C_A$. The **local** modules are those
whose action is unchanged by double braiding with $A$. CatLib constructs both tensor
products and proves the [dimension formulas](../results/AnyonCondensation.lean)

$$
\mathrm{FPdim}(\mathcal C_A)=
\frac{\mathrm{FPdim}(\mathcal C)}{\mathrm{FPdim}(A)},
\qquad
\mathrm{FPdim}(\mathcal C_A^0)=
\frac{\mathrm{FPdim}(\mathcal C)}{\mathrm{FPdim}(A)^2}.
$$

Local modules inherit a nondegenerate braiding. If $A$ is Lagrangian, the local category
is braided equivalent to vector spaces, and the converse holds. This gives three equivalent
tests for a nondegenerate braided fusion category.

- Its [Witt class](../results/Witt.lean) is zero.
- It admits a Lagrangian algebra.
- It is braided equivalent to the Drinfeld center of a fusion category.

Condensation preserves the Witt class. Proper condensation lowers dimension, and every
class has a **unique completely anisotropic representative** up to braided equivalence.
For positive ribbon structures the multiplicative central charge is a Witt invariant.
In particular, a central charge different from one obstructs every Lagrangian algebra.

<details>
<summary>Lean proof · A central charge obstruction to condensation</summary>

Build with `lake build CatLib.Witt`. The proof combines the Lagrangian criterion
with invariance of the central charge.

```lean
import CatLib.Witt

open CatLib CatLib.FusionCenter

theorem no_lagrangian_of_nontrivial_charge
    (X : Witt.Model ℂ) [Fintype (SimpleClass X.C)]
    (r : RibbonStructure X.C) (positive : PositiveRibbon r)
    (charge : multiplicativeCentralCharge r ≠ 1) : ¬ Witt.HasLagrangian X := by
  intro algebra
  have zero := (Witt.class_eq_zero_iff_hasLagrangian X).mpr algebra
  exact charge (Witt.charge_eq_one_of_class_zero zero positive)

#print axioms no_lagrangian_of_nontrivial_charge
```

</details>

### Braided quotients and their maps

Fix a braided fusion category $\mathcal C$. Write $F:\mathcal C\to\mathcal D$
for a dominant linear braided tensor functor with right adjoint $R_F$. Its induced
algebra is $B_F=R_F(\mathbf1)$. A map from $F$ to $G$ consists of a functor $U$
and a specified monoidal isomorphism $UF\simeq G$, up to compatible isomorphism.

The [DMNO construction](CondensationChains.md#reading-davydovmügernikshychostrik)
identifies a quotient through an algebra in the Müger center. CatLib recovers
**every comparison arrow** from the map of induced algebras. Over any field
[each algebra map lifts](../CatLib/FusionCategory/BraidedFactors.lean), and two lifts
of the same map admit a unique compatible monoidal isomorphism. Over an algebraically
closed field of characteristic zero, this gives an [equivalence of categories](../CatLib/FusionCategory/TransparentAlgebras.lean)
with the transparent connected étale algebras.

**Exact fiber sizes.** In characteristic zero over an algebraically closed field,
choose a weakly terminal quotient $Q$. Write $d(\mathcal D)=\mathrm{FPdim}(\mathcal D)$.
For $G:\mathcal C\to\mathcal E$, fix arrows $a:F\to G$ and $b:F\to Q$. Then

```math
\#\mathrm{Hom}(F,Q)=\frac{d(\mathcal C)}{d(\mathcal D)},\qquad
\#\lbrace c:G\to Q\mid c\circ a=b \rbrace=\frac{d(\mathcal D)}{d(\mathcal E)}.
```

The [first formula](../CatLib/FusionCategory/BraidedQuotientIndex.lean) counts
algebra maps into the induced unit of $Q$. The [second](../CatLib/FusionCategory/BraidedQuotientFibers.lean)
shows that every comparison extends, with a fiber size independent of the chosen
arrow. In particular, $\mathrm{Aut}(Q)$ acts transitively on maps $F\to Q$.

**Length of a condensation chain.** A strict step between connected étale algebra
classes has index at least two. If the longest chain above $A$ has length $h$, then
$2^h\mathrm{FPdim}(A)\leq\mathrm{FPdim}(\mathcal C)$.
An [index below four](../CatLib/FusionCategory/CondensationChains.lean) rules out
a proper intermediate class. When the upper algebra is pointed, every ordered
factorization of the index into integers greater than one occurs, and saturated
chains give exactly the prime factors [in any order](../CatLib/FusionCategory/Pointed/AlgebraChains.lean).

### Witt groups over different fields

For algebraically closed $k$ of characteristic zero, CatLib constructs compatible
group isomorphisms

$$
W(k)\simeq W(\mathbb C),\qquad sW(k)\simeq sW(\mathbb C).
$$

The [comparison on representatives](../CatLib/FusionCategory/Witt/FieldRepresentatives.lean)
uses a single identification of roots of unity for all ribbon twists. It preserves
fusion tables, rank, Frobenius–Perron dimension and complete anisotropy.
The [super-Witt comparison](../CatLib/FusionCategory/SuperWitt/FieldComparison.lean)
commutes with passage to super vector spaces. These comparisons involve choices.

The [property S theorem](../CatLib/FusionCategory/Witt/PropertySGenerators.lean)
turns separation up to reversal of braiding into independence of cyclic subgroups.
One application joins the adjoint $SU(2)$ models at every odd level from three
onward with the adjoint $SU(3)$ model at level four. Rank separates the $SU(2)$
levels. At the one possible collision, rank five, the $SU(3)$ table has a nontrivial
dual pair. This separates it even after reversing the braiding and yields
[explicit direct-sum coordinates](../CatLib/FusionCategory/Witt/AdjointGenerators.lean).

### Positive normalization of tensor functors

Let $F:\mathcal C\to\mathcal D$ be any complex-linear tensor functor between
unitary fusion categories. There is a **unique** family of positive invertible
endomorphisms $P_X$ of $F(X)$ such that the conjugated functor

$$
F_P(X)=F(X),\qquad F_P(f:X\to Y)=P_Y F(f) P_X^{-1}
$$

is unitary with the transported tensor structure. If $F$ already preserves adjoints,
the $P_X$ form a natural automorphism, so only the tensor constraints change.

[Reutter’s theorem](../papers/P20190624_Reutter_Unitarity/Main.lean) handles tensor
equivalences. The [general functor proof](../CatLib/FusionCategory/Unitarity/TensorFunctors.lean)
lets $\mathcal C$ act on $\mathcal D$ by $X\triangleright Y=F(X)\otimes Y$ and
retains the regular right action of $\mathcal D$. A unitary presentation of these
two commuting actions recovers a unitary replacement of $F$ by evaluation at the
unit. Polar decomposition supplies the positive correction.

For uniqueness, two corrections $P,Q$ give a monoidal comparison with component
$Q_X P_X^{-1}$. That comparison is unitary, so $Q_X^2=P_X^2$. Uniqueness of the
positive square root gives [equality object by object](../CatLib/FusionCategory/Unitarity/PositiveNormalization.lean).
For a [diagram indexed by a bicategory](../CatLib/FusionCategory/Unitarity/EquivalenceGroupoid/Diagrams.lean),
CatLib keeps the prescribed unitary structures at the vertices and compares the
entire lifted diagram with the original one.

### Unitarizability and Morita equivalence

A complex fusion category admits a unitary model exactly when its Drinfeld center
does. The [descent proof](../CatLib/FusionCategory/Unitarity/Morita.lean) uses the
canonical Lagrangian algebra $B$ in the center. Its multiplication initially comes
with no compatibility condition with the chosen dagger. The
[Q-system normalization theorem](../CatLib/TensorCategory/Condensation/SchurNormalization.lean)
transports a connected separable algebra to a normalized Q-system without a bound
on the multiplicities of its simple constituents. Its right modules carry a unitary
model. The canonical tensor equivalence then recovers $\mathcal C$.

Braided-equivalent centers therefore detect the same answer to unitarizability.
This proves Morita invariance. For a **Witt class**, the relevant statement is
existence of *some* unitary representative. CatLib [tests membership by maximal
condensation](UnitaryWitt.md) on the completely anisotropic representative.

## Modular tensor categories

A ribbon fusion category has a matrix $S$ whose entries are traces of double braidings.
A **modular tensor category** (MTC) is one for which $S$ is invertible. In CatLib,
the same condition appears in three forms. It detects transparent objects, makes
fusion matrices simultaneously diagonalizable, and supplies a representation of the
modular group.

### Recovering fusion from the S-matrix

In this section $d_a$ denotes the ribbon dimension of the simple $a$.
Use the positive Hopf link to define $S$.
Each normalized column $i\mapsto S_{ia}/d_a$ is a character of the fusion ring.
In the modular case these characters identify its complexification with the algebra
of functions on the simple labels.

For the center of a spherical fusion category, let $s$ be the normalized unitary matrix
and let $0$ denote the unit. Inverting the character table gives the
[Verlinde formula](../CatLib/FusionCategory/Center/Verlinde.lean)

$$
N_{ij}^{k}=\sum_a \frac{s_{ia}s_{ja}\overline{s_{ka}}}{s_{0a}}.
$$

The left side counts copies of a simple in an actual tensor product. CatLib also treats
[abstract modular data](../results/ModularData.lean) and the extra identifications needed
to realize a datum by a category. The [Hopf-link conventions](../CatLib/Modular/HopfLink.lean)
explain where a dual label or an inverse twist enters the formulas.

The [reconstruction theorem](#modular-reconstruction) runs in the opposite direction.
It starts with numerical data, determines the fusion spaces and recovers the category
from a solution of the associator and crossing equations.

### Indicators and the congruence subgroup theorem

The second Frobenius–Schur indicator of a simple object is zero for a non-self-dual
simple and $+1$ or $-1$ for a self-dual simple. In a spherical fusion category one can
read it from the twist of central induction.

```math
\mathrm{tr}\left(\theta_{I(V)}^2\right)
=\dim(\mathcal C)\,\nu_2(V).
```

The [higher indicators](../results/IndicatorsAndCongruence.lean) use rotation on invariant
tensor spaces. Rotation through $m$ steps on an $m$-fold tensor power is the identity,
so its trace lies in $\mathbb Q(\zeta_m)$.

**Exact congruence level.**
Vafa’s theorem gives finite order for each simple twist. Let $N$ be the least common
multiple of these orders. For the projective modular representation $\bar\rho$, CatLib
proves the [exact-level criterion](../CatLib/FusionCategory/Center/ProjectiveCongruence.lean)

$$
\Gamma(m)\subseteq\ker\bar\rho\quad\Longleftrightarrow\quad N\mid m.
$$

The projective image is finite. For the center of a spherical category, the normalized
linear action itself descends to $\mathrm{SL}_2(\mathbb Z/N\mathbb Z)$.

### Modular rank-finiteness

**Modular rank-finiteness.** For every $r$, there are only finitely many complex modular
tensor categories of rank at most $r$, up to linear ribbon equivalence. Neither weak
integrality nor pseudo-unitarity is required.

The arithmetic step in the [formal proof](../results/ModularRankFiniteness.lean) turns the
simple dimensions into positive weights

$$
u_i=\frac{|d_i|^2}{\sum_j |d_j|^2},\qquad \sum_i u_i=1.
$$

The rank controls a number field and a finite set of primes. The weights lie in a
finitely generated multiplicative group, and positivity rules out vanishing subsums.
The [unit equation theorem](../vendor/SubspaceTheorems/README.md) leaves finitely many
possibilities. CatLib converts that finiteness into bounds on fusion tables, applies
Ocneanu finiteness, then counts the possible braidings and twists.

One [family version](../CatLib/FusionCategory/Finiteness/RankFiniteness.lean) selects finitely
many representatives **from the family itself**. Another gives a useful numerical test.
An infinite sequence of MTCs with pairwise distinct global Frobenius–Perron dimensions
must have unbounded rank.

### Modular reconstruction

**An ideal determined by the input detects realizability in every rank.** Let $D$
be a finite [modular datum](../CatLib/Modular/DatumIdeal.lean) over an algebraically
closed field. Its normalized rows form an integral basis, so their products determine
the nonnegative integers $N_{ij}^l$. These integers specify a space of dimension
$N_{ij}^l$ for each fusion channel. The datum already determines which matrices must
be found, down to their sizes.

$$
D\text{ is realizable}\quad\Longleftrightarrow\quad
1\notin I_D,\qquad I_D\subseteq k[F,G,R,R^{-1}].
$$

Here $F$ and $R$ describe recoupling and braiding. Both $G$ and $R^{-1}$ are
independent families of variables for the inverse matrices. The
[generators](../CatLib/FusionCategory/Deformation/ModularAlgebra.lean) enforce the
inverse identities for $F,G$ and for the crossings, the triangle, the pentagon and
both hexagons. Two more equations connect these unknowns to the prescribed matrices.
Write $u$ for the vacuum and $\theta_i=T_i^{-1}$ in CatLib's convention.

```math
\theta_i\theta_j R_{ij}^l R_{ji}^l=\theta_l I_{N_{ij}^l},
\qquad
\theta_i R_{i i^*}^{u}=S_{ui} F^i_{i,i^*,i}[u,u].
```

The first equation specifies the **entire double braiding** on each multiplicity
space. A trace would lose that information. In the second equation the vacuum
channel has dimension one. Its crossing is invertible, forcing the vacuum entry
of the associator to be nonzero. That entry normalizes a duality map. A
[vacuum contraction](../CatLib/FusionCategory/FusionMultiplicity/VacuumContraction.lean)
supplies the other snake identity.

The proof now [builds the category on graded vector spaces](../CatLib/FusionCategory/FusionMultiplicity/BraidingReconstruction.lean).
The twist and dimension tests determine a [unique ribbon on that fixed model](../CatLib/FusionCategory/FusionMultiplicity/RibbonLabels.lean).
Balancing recovers every Hopf link. In the reverse direction, [extraction of symbols](../CatLib/FusionCategory/FusionMultiplicity/BraidedRecognition.lean)
retains the original labeling. Algebraic closedness converts existence of a solution
into properness of the ideal.

**Scope.** The integral basis in `ModularDatum` forces characteristic zero.
With [multiplicities and duality fixed separately](../CatLib/Modular/FixedMultiplicity.lean),
the test also works in positive characteristic and allows singular $S$ for ribbon
realizations. For [raw matrices](../CatLib/Modular/JointIdeal.lean) $S,T$, the theorem
quantifies over possible integer multiplicities. It supplies no uniform bound on that
search. Over a general field, [properness gives symbols over a finite extension](../CatLib/FusionCategory/Deformation/FiniteSymbols.lean).

## Symmetry and extensions

### Coherent lifts of modular symmetries

CatLib formalizes the Mignard–Schauenburg examples of [arbitrarily large families](../CatLib/Modular/MignardSchauenburg.lean)
of braided-inequivalent twisted doubles sharing modular data. Even on a single
category, an autoequivalence can fix every simple class. Both phenomena matter when
lifting a symmetry of $S,T$.

Fix a ribbon fusion category $\mathcal C$ over an algebraically closed field. Let $p$
send a ribbon autoequivalence class to its permutation of simple labels. Set
$K=\ker p$ and write $A$ for the tensor automorphism group of the identity functor.

```math
A=\mathrm{Aut}_{\otimes}(\mathrm{Id}_{\mathcal C}).
```

Given a group action $\rho$ on the numerical data, CatLib separates three tests.

1. **Individual lifts.** A label permutation determines a linear equivalence up to
   natural isomorphism. Its tensorator and inverse are unknown. Their inverse
   identities, associativity and preservation of the braiding give a
   [polynomial lifting ideal](../CatLib/Modular/LiftEquations.lean). It suffices
   to test simple pairs and triples. If a lift exists, its possible classes form
   a torsor under $K$.
2. **Multiplication.** Given individual lifts, pull back $p$ along $\rho$. A
   [splitting of the resulting extension](../CatLib/Modular/ActionClasses.lean)
   chooses lifts that multiply correctly up to isomorphism. For abelian $K$ the
   obstruction lies in $H^2(G,K)$. The splitting test also works for nonabelian $K$.
3. **Coherence.** For a fixed splitting the classical [categorical action obstruction](../papers/P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy/Main.lean)
   lies in $H^3(G,A)$. CatLib compares these classes **across all splittings**.
   Each element of $A$ acts by scalars on simples, so the label permutation alone
   determines the coefficient action. Conjugating a splitting by $K$ preserves the
   obstruction.

In particular, all splittings give values in the same cohomology group. The
[obstruction map](../CatLib/Modular/ActionObstruction.lean) descends to conjugacy
classes of splittings, and

$$
\rho\text{ lifts coherently}\quad\Longleftrightarrow\quad
0\in\mathrm{im}\bigl(\mathrm{ob}_3:
\mathrm{Spl}(\rho^*p)/K\longrightarrow H^3(G,A)\bigr).
$$

Choosing a base splitting identifies the domain with a nonabelian $H^1(G,K)$.
For **each individual splitting** with vanishing obstruction, the isomorphism
classes of coherent actions form a [torsor](../CatLib/Modular/CoherentFibers.lean) for $H^2(G,A)$.
The quotient by conjugation suffices for existence. Classifying the actions on the
fixed category retains the individual splittings.

**Coprime lifting theorem.** If $G$ is finite and its order is coprime to both
$|K|$ and $|A|$, [pointwise liftability suffices](../CatLib/Modular/ActionCoprime.lean).
Schur–Zassenhaus supplies a splitting even for nonabelian $K$. Coprimality with
$|A|$ kills the coherence obstruction and gives a unique action class over each
splitting. In the nondegenerate characteristic-zero case the second order is the
number of invertible simple classes.

For a nondegenerate base in characteristic zero, the next problem is to realize a
prescribed action by a braided crossed extension. CatLib identifies the
[fourth obstruction with the pullback of a universal class](../CatLib/FusionCategory/Grading/PicardExtensionCriterion.lean).
When it vanishes, twisting the associator makes the marked extension classes a
torsor for $H^3(G,k^\times)$. This is a different degree-three group from the one
that controls coherence above.

### Graded extensions

Fix a fusion category $\mathcal C$ and a finite group $G$. A faithful grading
makes each homogeneous component an invertible bimodule category over the
neutral component. Multiplication supplies equivalences of relative tensor
products, and the associator compares their composites.

With the neutral component identified with $\mathcal C$, the
[extension theorem](../CatLib/FusionCategory/Grading/ExtensionClassification.lean)
classifies these extensions by pointed homotopy classes of maps from $BG$
to the Brauer–Picard space of $\mathcal C$. For a braided neutral component,
the [braided crossed version](../CatLib/FusionCategory/Grading/CrossedExtensionClassification.lean)
uses the Picard space. It works even when the braiding is degenerate.

### Gauging a finite symmetry

Let a finite group $G$ act by tensor autoequivalences $T_g$ of $\mathcal C$.
The [equivariantization](../results/CategoricalSymmetry.lean) remembers an object together
with coherent isomorphisms from its translates. The functor
$X\mapsto\bigoplus_{g\in G}T_g X$ is both left and right adjoint to the forgetful functor.
In particular,

$$
\mathrm{FPdim}(\mathcal C^G)=|G|\mathrm{FPdim}(\mathcal C).
$$

CatLib recovers $\mathcal C$ by taking modules over the induced unit. For a
$G$-crossed braided fusion category it also proves an exact criterion for **gauging**.
The gauged category is nondegenerate if and only if the grading is faithful and
the neutral component is nondegenerate.

For a fixed group the [biequivalence theorem](../CatLib/TensorCategory/Crossed/Gauging/Biequivalence.lean)
also tracks the marked copy of $\mathrm{Rep}(G)$, the functors preserving the
marking and the transformations between them. Both composites are equivalent to
the identity by pseudonatural transformations with invertible modifications.

## Braids, subfactors and surfaces

### Faithful representations of braid groups

The [braid group proofs](../results/BraidGroups.lean) distinguish braids in
three ways. Artin’s action on a free group is faithful. The Lawrence–Krammer
representation proves **linearity of braid groups**. Finite-type invariants
also separate braids. The combinatorial theory includes unique greedy normal
forms and a primitive recursive decision procedure for conjugacy of braid words.

### The Jones index theorem

For inclusions of type $\mathrm{II}_1$ factors on Hilbert spaces, CatLib
determines the [entire index spectrum](../CatLib/OperatorAlgebra/Subfactor/IndexValues.lean).

```math
\lbrace [M:N] \rbrace
=\lbrace 4\cos^2(\pi/n)\mid n=3,4,\ldots \rbrace\cup[4,\infty].
```

The [restriction below four](../CatLib/OperatorAlgebra/VonNeumann/IndexBelowFour.lean)
gives the same discrete series that appears for [connected Frobenius algebras](#the-seven-small-indices).
For factors, [two-row Wenzl towers](../CatLib/OperatorAlgebra/Subfactor/DiscreteIndices.lean)
realize every discrete value. A separate [construction](../CatLib/OperatorAlgebra/VonNeumann/IntervalSubfactor.lean)
realizes the continuous range, including an inclusion of infinite index.

### Conformal blocks in every genus

The [handle construction](../CatLib/ModularFunctor/HandleBlocks.lean) expresses
the state space of a closed surface of genus $g$ as a space of morphisms from
the tensor unit. Write $s$ for the normalized modular matrix and $0$ for the
unit label. The [surface Verlinde theorem](../results/ConformalBlocksAndModularFunctors.lean)
gives

```math
\dim V(\Sigma_g)=\sum_a s_{0a}^{\,2-2g}.
```

At genus one every summand is one, so the torus dimension is the rank.
At genus two the same formula sums the inverse squares of the vacuum row entries.

## Fusion 2-categories

In a 2-category $\mathcal B$, the arrows from $X$ to $Y$ form a category.
Composition makes $\mathrm{End}_{\mathcal B}(X)$ monoidal. At the tensor unit of
a fusion 2-category, interchange supplies something extra, a **braiding** on the
category of loops

$$
\Omega\mathcal B=\mathrm{End}_{\mathcal B}(\mathbf 1).
$$

The [higher category library](../CatLib/TwoCategory/README.md) develops these constructions
for bicategories and Gray monoids. The [theorem audit](../CatLib/TwoCategory/Audit/README.md)
compares the formal definitions with their sources.

### Reconstruction from a generator

A finite semisimple 2-category admits a generator $G$. Its endomorphisms form a
multifusion category, and precomposition makes $\mathrm{Hom}(G,X)$ a module
category. The [reconstruction theorem](../CatLib/TwoCategory/Reconstruction.lean) shows
that this assignment gives a biequivalence

$$
\mathcal B\simeq\mathrm{Mod}\left(\mathrm{End}_{\mathcal B}(G)\right),
\qquad X\longmapsto\mathrm{Hom}_{\mathcal B}(G,X).
$$

For a connected finite semisimple 2-category, **any simple object works**.
For a fusion 2-category, the tensor unit gives a canonical candidate.

- [Comparison at the unit](../results/FusionTwoStructure.lean) recovers the entire underlying bicategory exactly when it is connected.
- Without connectedness, the same comparison still recovers the [component containing the unit](../CatLib/TwoCategory/Structural/Connected/README.md).
- For two condensations from a common object, the [Morita criterion for condensates](../CatLib/TwoCategory/Structural/Connected/Presentation.lean) identifies equivalent targets by testing the two separable algebras in its loop category.

These are equivalences of underlying bicategories. The reconstruction uses the braided
fusion category of loops without requiring a monoidal comparison on the resulting
module bicategory.

### Dimension from the connected components

Choose a simple $X_c$ in each component $c$. The [Douglas–Reutter dimension](../CatLib/TwoCategory/Structural/Dimension/README.md)
of the underlying finite semisimple 2-category is

```math
\dim(\mathcal B)=
\sum_{c\in\pi_0(\mathcal B)}
\frac{1}{\dim\!\left(\mathrm{End}_{\mathcal B}(X_c)\right)}.
```

Here the denominator is the **intrinsic categorical dimension** of a fusion category.
Linked simples have Morita-equivalent endomorphism categories, so the sum is independent
of the representatives. CatLib proves invariance under linear biequivalence and total
positivity when the component set is nonempty.

| Input | Dimension |
| --- | --- |
| [Module categories](../results/FusionTwoStructure.lean) over a fusion category $\mathcal C$ | $1/\dim(\mathcal C)$ |
| [Graded 2-vector spaces](../CatLib/TwoCategory/Pointed/Graded/README.md) for a finite group $G$ | The order of $G$ |
| A fusion 2-category with a tensor-invertible representative in every component | The number of components divided by $\dim(\Omega\mathcal B)$ |

In particular, a **connected** fusion 2-category has dimension one exactly when its
loop category has a single simple isomorphism class. Both conditions characterize the
bosonic strongly fusion case.

<details>
<summary>Lean proof · Detecting dimension one by counting simple loops</summary>

Build with `lake build CatLib.TwoCategory.Structural.Dimension.Fusion`.
The two equivalences in the proof meet at `Gray.IsStronglyFusion`.

```lean
import CatLib.TwoCategory.Structural.Dimension.Fusion

open CategoryTheory CatLib CatLib.TwoCategory

theorem dimension_one_iff_one_simple_loop
    {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear ℂ (X ⟶ Y)]
    {G : Gray.MonoidStructure B} (h : Gray.IsFusion ℂ G) (hc : Connected B) :
    letI := h.finite
    dimension ℂ B = 1 ↔ Nat.card (SimpleClass (EndMonoidal G.unit)) = 1 := by
  exact (h.dimension_eq_one_iff_stronglyFusion hc).trans h.stronglyFusion_iff_rank_one

#print axioms dimension_one_iff_one_simple_loop
```

</details>

### The loop obstruction to braiding

The loop category of a fusion 2-category is braided even before a braiding on the
2-category has been chosen. A braiding one level higher forces the loop braiding to
be **symmetric**. For any ribbon structure on the loops, double braiding is then the
identity, so the ordinary S-matrix factors as

$$
S_{ij}=d_i d_j,\qquad \mathrm{rank}(S)=1.
$$

The unit entry is one, which rules out rank zero. This gives an
[obstruction to a Gray braiding](../CatLib/TwoCategory/Gray/Braided/Fusion.lean).
If the loops are Müger nondegenerate and have more than one simple class, the fusion
2-category cannot admit such a braiding. In a braided fusion 2-category, the loops are
modular precisely when they are braided equivalent to finite-dimensional vector spaces.

The [higher center and pairing results](../results/HigherCenters.lean) also study a
different matrix, pairing **a surface with a loop**. For pointed models CatLib proves
orthogonality, inversion and factorization for this framed pairing.

### Higher Morita theory and anyon condensation

In the [Deligne model of 2Vect](../CatLib/TwoCategory/HigherAlgebra.md), an algebra has a
multiplication functor from the Deligne square and a unit functor from vector spaces.
Restricting to exterior tensors recovers a bilinear monoidal product. CatLib compares
strong algebra maps, constructs a biequivalence for internal modules and identifies
the connected rigid case with fusion categories.

For a braided fusion category $\mathcal A$ in this model, the loops on the regular
local module recover the Müger center of $\mathcal A$. The
[recognition theorem](../CatLib/TwoCategory/Local/Lagrangian.lean) gives an exact test.

> The underlying bicategory of local modules is biequivalent to 2Vect if and only if
> it is connected and $\mathcal A$ is Müger nondegenerate.

Connectedness is a condition on simple **module objects**. In the braided-module
description, each simple module category must contain a nonzero object with trivial
holonomy against every object of $\mathcal A$. The [higher condensation guide](../CatLib/TwoCategory/HigherCondensation.md)
explains the remaining work on the tensor product and braiding of local modules.

### Pointed models and fourth cohomology

The [graded 2-vector space construction](../results/PointedFusionTwoCategories.lean)
assigns a finite semisimple category to each degree of a finite group $G$.
Simple objects are concentrated in one degree and have rank one there.
Convolution of two such objects multiplies their degrees.

There is a useful shift in the cohomology controlling the coherence data.

| Model with fixed labels | Coherence datum | Gauge classes |
| --- | --- | --- |
| Pointed fusion category | Scalar associator on three group elements | $H^3(G,\mathbb C^\times)$ |
| [Scalar pointed 2-category](../CatLib/TwoCategory/Pointed/Pentagon/README.md) | Pentagonator comparing the two associator composites on four group elements | $H^4(G,\mathbb C^\times)$ |

For the scalar skeleton, CatLib proves [finiteness at bounded rank and formal rigidity](../CatLib/TwoCategory/Structural/Rigidity/README.md).
The classification fixes the lower operations and varies the scalar coherence data.
The [graded linear completion](../CatLib/TwoCategory/Pointed.md) has its own comparison questions.

**A calculation with fluxes.** Fixing a flux $g$ turns the 4-cocycle into a 3-cocycle
on the centralizer $C_G(g)$. In the [permutation example](../CatLib/TwoCategory/Pointed/Symmetric.lean)
for $S_3$, the identity, a transposition and a three-cycle give centralizers of orders
$6,2,3$. The [executable examples](../Tests/PointedComputation.lean) also compute the cyclic
and twisted Klein four cases.

### Four-dimensional state sums

A 4-simplex has five tetrahedral faces. CatLib constructs the two oriented **10j forms**,
pairs the tetrahedral spaces and contracts the resulting network. The
[partition function theorem](../results/FourDimensionalStateSums.lean) identifies the
categorical contraction with its expansion in local bases.

For a finite group $G$ and a normalized 4-cocycle $\pi$, a field assigns an element to
each edge and satisfies $g_{ij}g_{jk}=g_{ik}$ on every triangle. The pointed state sum
on a closed ordered presentation $K$ with $v$ active vertices is

$$
Z_{G,\pi}(K)=
\frac{1}{|G|^v}
\sum_{g\ \mathrm{flat}}
\prod_{\sigma\in K}
\pi(g_{01},g_{12},g_{23},g_{34})^{\epsilon_\sigma}.
$$

Each factor uses the edges of its own simplex, with the sign determined by orientation.
CatLib proves [invariance under the 1–5, 2–4 and 3–3 Pachner moves](../CatLib/TwoCategory/StateSum/Pointed/Pachner.lean)
and [independence of the cocycle representative](../CatLib/TwoCategory/StateSum/Pointed/Stokes.lean).

**Evaluate the four-sphere.** Present $S^4$ as the boundary of a 5-simplex.
There are six vertices and six facets. Five freely chosen transports determine a flat
field, and the product of the six cocycle weights is one. The
[sphere calculation](../CatLib/TwoCategory/StateSum/Pointed/Sphere.lean) reduces to

$$
Z_{G,\pi}(S^4)=\frac{|G|^5}{|G|^6}=\frac{1}{|G|}.
$$

Thus every twist for $S_3$ gives $1/6$ on this presentation. With boundary, the
[transfer matrices](../CatLib/TwoCategory/StateSum/Pointed/Transfer.lean) compose by
matrix multiplication. The [scope of the invariant](../CatLib/TwoCategory/StateSum.md#scope-of-the-invariant)
also describes the [nonpointed PL invariant](../CatLib/TwoCategory/StateSum/Invariant.lean)
for spherical prefusion 2-categories and singular combinatorial four-manifolds.

## Try CatLib

**A multiplicity bound from rationality.**

In a complex fusion category of rank three with rational global Frobenius–Perron dimension,
no simple object can appear twice in a tensor product of simples.
The proof combines three consequences of the [rank-three classification](../results/LowRankFusionRings.lean).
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

Install [Elan](https://github.com/leanprover/elan), then run the [example](../Tests/Readme.lean).
The repository pins [Lean](../lean-toolchain) and [Mathlib](../lakefile.toml) to 4.35.0.

```sh
git clone https://github.com/shencebebetterme/CatLib.git
cd CatLib
lake exe cache get
lake build CatLib.Classification.RankThree.Consequences
lake env lean Tests/Readme.lean
```

To try the [central charge](#condensation-and-the-witt-group) or [simple loop](#dimension-from-the-connected-components)
proof, expand its Lean block, build the indicated module and save the block as `Example.lean`.
Run `lake env lean Example.lean` from the repository root.
