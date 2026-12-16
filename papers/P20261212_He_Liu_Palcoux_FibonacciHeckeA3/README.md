# The Morita class of the Fibonacci Hecke category of type A₃

[Lean reader](Main.lean) · [Regression tests and axiom audit](../../Tests/MoritaClassification.lean) · [He, Liu and Palcoux](https://hexagonmath.org/2612.01445v2) · [Pinned calculation files](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/tree/06791ddc0b73d60a93c07a86489a0de0fbd4b919)

**Main theorems.** [Theorem 1.1](Impl/MoritaClass.lean) counts eleven indecomposable module classes and seven tensor classes, identifies the two Morita classes and separates their representatives by their based Grothendieck rings. [Theorem 1.2](Impl/Comparison.lean) proves categorical Morita equivalence, braided tensor equivalence of the centers and tensor equivalence of the two even parts.

## How the categories are specified

The theorems quantify over positive realizations of the two presentations in the paper. The ambient scalar field is ℂ. The fusion categories and the module and tensor equivalence classes are small, with objects and morphisms in universe zero. The auxiliary linear category of the connection can live in larger universes.

* [`Principal A`](Impl/Principal.lean) gives the principal even category, its odd module and the incidences of the basic odd generator. The dual even part is the Morita partner of that module. [`Principal.index`](Impl/PrincipalIndex.lean) derives the index φ⁴. The [based ring proof](Impl/PrincipalBased.lean) recovers all 343 structure constants.
* [`Horizontal.Corner`](Impl/Horizontal/Corner.lean) specifies the elementary connection of [12] in the gauge of `connection57.json`. It consists of the four-graph action on the 28 vertices, its elementary adjunction, the two elementary crossings and the regular right action of the principal category. Its only required vertex identifications are 1, 2 and 4. These self-dual objects have the same labels on the horizontal and vertical graphs. The odd incidence in `Principal` uses the vertical order, which exchanges the two mutually dual labels 5 and 6 relative to horizontal order.
* [`HeckeRules C`](Impl/ModuleClasses.lean) gives 24 simples, the unit and three self-dual generators with the specified right multiplication rules. [Positive recognition](Impl/Adjacent/Recognition.lean) proves uniqueness up to marked linear tensor equivalence. [`Principal.hecke_dual`](Impl/Comparison.lean) constructs such a realization inside the Morita class of the given principal category. [`Principal.seven_classes`](Impl/MoritaClass.lean) therefore needs no independently supplied Hecke category.

[`Principal.equivalent`](Impl/Comparison.lean) shows that any two positive realizations of the principal presentation are linearly tensor equivalent. Their connections may live in different ambient categories. The proof constructs a Hecke dual for one realization and uses [`Principal.recognize_even`](Impl/Comparison.lean) to identify the other as the unique noncommutative rank-seven tensor class in its Morita class.

The corner includes a coherent categorical action and a compatible adjunction. The numerical array alone does not specify such an action. No center spectrum, S column, module count, Morita equivalence or algebra solution is assumed. The formalization starts at the categorical presentation of the subfactor in [12]. Construction of a von Neumann algebra inclusion realizing that connection, and the existence proof for the principal presentation itself, lie outside these theorems.

The numbering follows the supplied December 2026 draft of `Morita_Classification.pdf` (SHA-256 `cbb19e1fac909839d3eceaf8eb34a06fc34e80c5791518acb527db347c514967`). The authors’ public copy includes later textual revisions. Their repository supplies the elementary cells and numerical witnesses. Reference [12] is the [rank-seven paper by Palcoux](https://hexagonmath.org/pdf/2612.01122v1). The main namespace is `CatLib.MoritaClassification`.

## Reading Table 1

[`Classification`](Impl/Classification.lean) gives the rank fibers on the module quotient and a bijection between rows and tensor classes. [`Classification.based_iff`](Impl/Separation.lean) compares any two representatives in the class. Two representatives are linearly tensor equivalent exactly when there is a bijection on simple classes preserving all fusion multiplicities.

| Module rank | Number of module classes | Dual rank | Invertible simples in the dual | Representative |
|---:|---:|---:|---:|---|
| 2 | 2 | 7 | 1 | Principal even category |
| 4 | 2 | 8 | 2 | Bimodules over 𝟙 ⊞ X₅ |
| 8 | 2 | 8 | 1 | Induction from a rank-two adjacent module |
| 10 | 1 | 7 | 1 | Bimodules over 𝟙 ⊞ [2132] ⊞ [12321] |
| 12 | 1 | 12 | 1 | Induction from the regular Fibonacci bimodule |
| 16 | 2 | 12 | 2 | Induction from the rank-four adjacent module |
| 24 | 1 | 24 | 1 | Hecke category |

[Diagram reversal](Impl/TableExchange.lean) fixes the unique module in each row of size one. In every row of size two it exchanges the two classes and preserves the dual tensor class. The result holds for any linear tensor autoequivalence reversing the three generators.

[`TableRepresentatives`](Impl/Representatives.lean) identifies the classes by actual algebras and bimodule categories. [Both endpoint restrictions](Impl/Representatives/Endpoints.lean) are regular. The [rank-four inducing algebra](Impl/Representatives/Odd.lean) is unique up to algebra isomorphism in each adjacent parabolic. Its carrier is the unit plus the unique simple of dimension 2 + √5. This specifies the odd module on the six-simple side of 2D2 by its dual canonical algebra, following [Grossman, §4](https://arxiv.org/abs/1612.07185). The identification is categorical and does not construct a separate operator algebra model of 2D2.

## The action classification

Start with [`Actions.theorem6_1`](Impl/ActionClassification.lean). Its inputs are a fusion category over an algebraically closed field, 24 numbered simples, the unit label, self-duality of the three generators and their right multiplication coefficients. The action is a nonempty indecomposable finite semisimple linear module category. The conclusion gives a unique row of the catalog and a simultaneous numbering of the module simples for all three matrices.

1. [Reduced words](Impl/Actions/Words.lean) label the 24 permutations. [`hecke_dimensions`](Impl/Symmetry.lean) derives the simple dimensions from the multiplication rules.
2. At a simple of least positive module dimension the three generator matrices have zero diagonal. The free modules on this simple have a Gram matrix linear in the internal-end multiplicities.
3. [`Exhaustive.profile`](Impl/Actions/Exhaustive.lean) proves exhaustiveness using integer inequalities. After inversion and the loop constraints, thirteen nonnegative integers remain. Each rejected branch exhibits an integral combination with negative squared norm. The proof covers the unbounded tails. The [extra profile](Impl/Actions/Nonminimum.lean) would give a vector of squared norm one whose dimension is strictly between zero and the minimum.
4. [`IntegralGram.equiv`](../../CatLib/LinearAlgebra/IntegralGram.lean) uses an integral left inverse to recover the incidence matrix up to column permutation. [`classify_minimum`](Impl/ActionClassification.lean) recovers the three matrices and the internal-end profile at any minimum. [`Model.hasLift_iff`](Impl/MinimumAlgebra.lean) identifies existence of a categorical lift with a connected separable algebra on the corresponding object.

| Module rank | Labeled triples | Four-vertex endpoint components | Dual rank from the fixed vector |
|---:|---:|---:|---:|
| 2 | 1 | 0 | 7 |
| 4 | 1 | 0 | 8 |
| 6 | 1 | 0 | 15 |
| 8 | 2 | 2 | 8 |
| 10 | 1 | 2 | 7 |
| 12 | 1 | 2 | 12 |
| 16 | 2 | 4 | 12 |
| 18 | 0 | — | 15 |
| 24 | 1 | 6 | 24 |

See [the triples](Impl/Actions/Catalog.lean), [their profiles](Impl/Actions/Profiles.lean), [endpoint exchange](Impl/Actions.lean) and [the ranks](Impl/FixedVectors.lean). The rank-six triple solves the matrix relations. The pivotal restriction obstruction rules out its categorical lift.

## Counting genuine module equivalences

[`HeckeRules.actionRow`](Impl/ModuleClasses.lean) descends the action classification to CatLib's quotient of nonzero indecomposable semisimple modules by module equivalence. [`count_modules`](Impl/Counting.lean) decomposes its cardinality as a sum over the ten fibers. The regular fiber has cardinality one. The rank-10, rank-12 and both rank-16 fibers have cardinality at most one, and contain a class exactly when their algebra exists.

For [rank ten](Impl/RankTen/MixedGram.lean) and [rank sixteen](Impl/Adjacent/Sixteen.lean), the proof uses the Gram matrix of the free left modules for the algebra of one lift acting on the other. Every nonnegative integral factorization contains a column supported at the root with coefficient one. The corresponding simple has the root as its underlying object, so [the action gives a unital algebra isomorphism](Impl/Adjacent/Lift.lean) to its internal end. This proves uniqueness even without choosing associator coordinates.

[Restriction of internal ends](Impl/Adjacent/Restriction.lean) produces the parabolic algebras. A rank-two lift gives both rank-eight rows. A rank-ten lift gives both rank-sixteen rows and rank twelve. [`count_large_positive`](Impl/Ten/Existence.lean) proves all five counts for ranks at least ten from pseudo-unitarity and the marked Hecke rules. [`exchangeFiber`](Impl/Twist.lean) acts on actual module classes, given a tensor autoequivalence reversing the endpoints.

CatLib's general [`range_dualClass`](../../CatLib/FusionCategory/Finiteness/MoritaClasses.lean) identifies the image of the dual construction with the full Morita class, formed as a set of tensor equivalence classes. Precomposing the module action with a tensor autoequivalence preserves this image pointwise.

## Counting maps between profile algebras

[The map criterion](Impl/ProfileMaps.lean) compares algebras on **different** carriers. Under `HeckeRules` and `HeckeCenter`, take any two separable algebras with the indicated profiles. For the seven source profiles below, `HeckeCenter.profile_maps` proves that every unital map is unique when it exists. Each entry denotes a profile of the category of right modules.

| Source | Targets admitting a map |
|---|---|
| 8 | 8, 2 |
| 8′ | 8′, 2 |
| 10 | 10 |
| 12 | 12, 2, 4, 6 if realized |
| 16 | 16, 4 |
| 16′ | 16′, 4 |
| 24 | Every realized profile |

The rank-six target is a conditional case in this test. [Simultaneous realization](Impl/RealizedMaps.lean) uses the classification to choose the nine surviving marked profiles and excludes rank six. `Principal.summand_without_map` gives a Morita partner in which the rank-16 carrier is a retract of the rank-eight carrier and no algebra map exists in that direction. Repeated ranks keep the two endpoint markings separate. In particular every algebra endomorphism in the seven source profiles is the identity. This concerns actual maps of algebras. Invertible objects of the dual can also move the chosen root.

* [Action columns](../../CatLib/FusionCategory/Morita/ActionColumns.lean) identify algebra homomorphisms into an internal end with individual unit columns by Schur's lemma. [The regular module](../../CatLib/FusionCategory/Morita/RegularColumns.lean) turns this into a count of maps between arbitrary connected separable algebras.
* [Same-profile rigidity](Impl/Adjacent/Rigidity.lean) gives a unique isomorphism at ranks 10, 12, 16 and 24 over an algebraically closed field from the marked generator rules alone. At rank eight the [six factorizations](Impl/Adjacent/EightBounds.lean) have widths 4, 6, 7, 7, 8 and 10. A width-six factor has two roots, a width-eight factor has one, and the others have none. The [center calculation](Impl/Adjacent/EightOverlap.lean) selects width eight.
* The rank-16 carrier is a summand of the corresponding rank-eight carrier. [Deleting a proposed unit column](Impl/Adjacent/NoSixteenEight.lean) would force mixed rank six, in contradiction with mixed rank eight. The [rank-ten obstructions](Impl/Adjacent/TenObstruction.lean) use two integral quadratic forms.
* [Partial Gram recovery](../../CatLib/LinearAlgebra/GramExtraction.lean) extracts columns from orthonormal row combinations and passes to the residual. For row denominators, divisibility of the row combinations in the unknown factor is an explicit hypothesis.

[The trace criterion](Impl/TraceClassification.lean) strengthens the based-ring comparison. For representatives already in the Morita class, `Principal.pairingTrace_iff` characterizes linear tensor equivalence by equality of the single integer ∑ᵢⱼₖ Nᵢⱼᵏ Nⱼᵢᵏ. In order of increasing module rank the seven values are 1093, 1114, 1133, 1154, 1175, 1194 and 1255. The fixed vector with parameters $a,c$ has trace $1255-61a-40c$. This uses the principal presentation, its specified connection corner and pseudo-unitarity.

## From the center of the source to all its Morita partners

[`HeckeCenter`](Impl/Restriction.lean) records a spherical pivot, the labels of the 29 central simples, their twists and seven columns of the normalized S matrix. [Modular recognition](Impl/Modular/Recognition.lean) reconstructs all seven columns from the vacuum column and twists. The [simultaneous list of dimensions and twists](Impl/Modular/Dimensions.lean) is enough to identify the vacuum and its scale. [`exists_transport`](Impl/Transport.lean) transfers these data to any Morita partner. The proof recovers positivity from the vacuum column. The [overlap with the regular category](../../CatLib/FusionCategory/Center/MoritaOverlap.lean) and [mixed overlap](../../CatLib/FusionCategory/Center/MixedOverlap.lean) are proved in CatLib.

* [`HeckeCenter.ranks`](Impl/Overlap.lean) gives the seven rank pairs for every actual Morita witness. It uses the marked fusion rules and the spherical center data of the source alone. It also excludes the rank-six algebra.
* [`HeckeCenter.rank_of_based_iso`](Impl/Table.lean) separates the rows by the multiplication tables of the duals. The [sum of the products of opposite structure constants](Impl/Restriction/Separation.lean) recovers the induction column. No dimension lists are needed for separation.
* [`count_outside_two_four`](Impl/Table.lean) proves that the total count equals seven plus the counts of the two small fibers, given a rank-two and a rank-ten lift. This uses [rank-eight uniqueness](Impl/Adjacent/Eight.lean) with the mixed overlap.

The small ranks use the actual category of right exact linear module functors. [Normalized mixed dimensions](../../CatLib/FusionCategory/Dimension/MixedNormalized.lean) measure their action on the two dimension vectors. The [action character](../../CatLib/FusionCategory/Center/ActionCharacter.lean) computes traces by induction to the center. [Reflection](../../CatLib/TensorCategory/Module/MoritaReflection.lean) recovers a module equivalence of the original targets from an equivalence over the reverse dual.

* [The exceptional based ring](Impl/Restriction/Identification.lean) follows from the fixed vector `candidate 2 1`. The [rank-two bound](Impl/Adjacent/Two.lean) uses only `HeckeRules` and `HeckeCenter` and gives the simple of weight `1 + φ` between inequivalent lifts.
* [The two exceptional algebra constructions](Impl/ExceptionalAlgebras.lean) take the channel coordinates as input. [Proposition 8.2](Impl/FourExistence.lean) sends the algebra on `𝟙 ⊞ X₅` back through the [Morita two-equivalence](../../CatLib/FusionCategory/Finiteness/MoritaPreimage.lean). The [two columns of the image of the regular module](Impl/FourBound.lean) rule out rank eight.

## From the exceptional category to the Hecke category

[The rank-two construction](Impl/Initial.lean) starts with the center of a noncommutative rank-seven category and the X₆ coordinates. The algebra gives six right modules. The [trace at the largest simple](Impl/Adjacent/TraceSix.lean) determines the rank-eight dual. [Equality of dimensions and norms of internal ends](../../CatLib/FusionCategory/Dimension/PairedEnds.lean) identifies the restriction to a six-simple fusion subcategory as the regular action. The [double dual](../../CatLib/FusionCategory/Morita/RegularRestriction.lean) then acts through that subcategory with reversed tensor product, hence on the [complementary two simples](Impl/Adjacent/Complement.lean).

[Recognition](Impl/Recognition.lean) identifies the multiplication rules of the dual of any such rank-two module by [restriction from the center](Impl/Restriction/Generators.lean). [Positive recognition](Impl/Adjacent/Recognition.lean) lifts the label-preserving linear equivalence to a tensor equivalence. The [generator interchange proof](../../CatLib/FusionCategory/GeneratorInterchange/Extension.lean) extends the mixed squares from generators to all objects. [Theorem 3.1](Impl/Theorems.lean) combines these results.

* [`Principal.exceptional_center`](Impl/Palcoux/Center.lean) starts from the graph and pseudo-unitarity. The [induction Gram matrix](Impl/Palcoux/Gram.lean) and its [four eigenspaces](Impl/Palcoux/Columns.lean) give the primary central labels. [Rotation traces](Impl/Palcoux/Grouped.lean) and [Witt vectors](../../CatLib/NumberTheory/WittTrace.lean) give the [descent argument](Impl/Palcoux/Descent.lean) for five-power twist support. The [census](Impl/Palcoux/Census.lean), [Fourier calculation](Impl/Palcoux/Fourier.lean) and [last ten twists](Impl/Palcoux/Bottom.lean) determine [all 29 labels](Impl/Palcoux/Labels.lean). [`Palcoux.modal`](Impl/Palcoux/Actual.lean) verifies the modular identities on the actual center.
* `HeckeCenter.theorem1_2_of_cells` compares both even parts to a positive Hecke realization. [Theorem 1.2](Impl/Comparison.lean) supplies the center, the algebra on the largest simple plus the unit, and the hypotheses on both even parts from the principal presentation.
* `HeckeCenter.theorem1_1_of_cells` needs only the principal side of that comparison. It uses the X₅ coordinates in addition. [Transport of the X₅ multiplication](Impl/X5Transport.lean) carries uniqueness as well as existence to the reverse dual.
* [Proposition 10.1](Impl/Restriction/Profiles.lean) determines the simple dimensions for every row from the Hecke rules and center alone. [Evaluation of endofunctors](../../CatLib/FusionCategory/Dimension/EvaluationGram.lean) supplies the Gram matrices for the larger ranks. The [invertible counts](Impl/Restriction/Invertibles.lean) are proved on the same partners.

## Computing the algebra coordinates

* [Horizontal compression](Impl/Horizontal/Corner.lean) uses the right action, mates of the elementary adjunction and splitting of idempotents to construct the intermediate translations. [X₆](Impl/Horizontal/X6Lift.lean) and [X₅](Impl/Horizontal/X5Lift.lean) follow by checking both crossing directions at each step. [Regular translation](../../CatLib/FusionCategory/Connection/Regular.lean) identifies tensor morphisms with the path spaces. The [vertical transport proof](../../CatLib/FusionCategory/Connection/Transport.lean) derives the recurrences for caps and trivalent vertices.
* The [path frame](Impl/Flat/Frame.lean) and [tree formulas](Impl/Flat/Trees.lean) use the same order as the packed columns. The kernel checks the vertical paths `0 → 21 → 2 → 22 → 1` and `0 → 21 → 2 → 22 → 1 → 25 → 4`. [X₆](Impl/Flat/X6/Cells.lean) uses all 19 scalar and 525 trivalent coordinates. On the last edge the proof [contracts the output first](Impl/Flat/Project.lean) and checks exactly the four pairings needed for associativity. The [X₅ transport](Impl/Flat/X5/Cells.lean) checks both complete matrices and the cap. The [25 rows of the polar form](Impl/AlgebraX5/Contractions.lean) then control both existence and uniqueness. All packed integer comparisons use a [proved radix bound](Impl/Flat/Verify.lean).
* For rank ten the [pentagon and the categorical squared norm](../../CatLib/FusionCategory/Fibonacci/Normalize.lean) determine the positive Fibonacci recoupling matrices. The [square](../../CatLib/FusionCategory/Fibonacci/Square.lean) and [digon](../../CatLib/FusionCategory/Fibonacci/Digon.lean) identities propagate the generator interchanges. Fourteen [path comparisons](Impl/Ten/GaugeData.lean) normalize the remaining scalars and give a [presentation by left and right generator edges](Impl/Ten/GaugePresentation.lean). The [recursive path evaluation](Impl/Ten/Evaluation.lean) and [all 130 paths](Impl/Ten/PathCells.lean) give the binary vertices and the coefficients of their composites.
* [Endpoint reversal](Impl/Adjacent/Recognition.lean) follows by applying positive recognition to the reversed labeling. [The joint Gram obstruction](Impl/Adjacent/TwistedFixed.lean) applies directly to a reversing tensor autoequivalence. The separate [induction argument for the extension](Impl/DiagramInduction.lean) uses a two-coset description and four rows of the extension data.

## Counting the classes

[`HeckeCenter.classification_of_cells`](Impl/Classification.lean) takes a small complex fusion category with the Hecke rules and center data. It uses an endpoint-reversing tensor autoequivalence, one rank-two action, and the coordinate data for the two algebras in §§8 and 9.

1. Suppose a rank-two action were fixed by reversal. [Coinduction from the two actions](../../CatLib/FusionCategory/ModuleCoinduction/Joint.lean) puts both families in one category of bimodule functors. [Averaging](../../CatLib/FusionCategory/Rigidity/TwistedAverage.lean) gives equivariant inner inverses. The [integral Gram factorization](../../CatLib/FusionCategory/Morita/BimoduleGram.lean) of the resulting Hom dimensions contradicts the [nine-row obstruction](Impl/Adjacent/TwistedBlock.lean).
2. [Restriction preserves minimum weight](Impl/FourMinimum.lean). Precomposition by a basic functor between the two rank-two modules exchanges the two congruence conditions. [Theorem 8.3](Impl/FourExchange.lean) counts the rank-four fiber and proves that the involution exchanges its classes.
3. [The orbit argument](Impl/Orbits.lean) proves that two duals are tensor equivalent exactly when the module ranks coincide. [The cardinality proof](Impl/Cardinalities.lean) gives the counts `2, 2, 2, 1, 1, 2, 1`, eleven in total, and a bijection between the seven rows and the categorical Morita class. The [transfer algebra isomorphism](../../CatLib/FusionCategory/Center/TransferBlocks.lean) shows that only the row of module rank ten has commutative Grothendieck ring.
4. [The seven odd vertices](Impl/Principal.lean) give overlap seven. This forces the dual even category to have the exceptional induction vector as well. [`HeckeCenter.even_parts`](Impl/Classification.lean) derives a linear tensor equivalence from the principal rank-two comparison and the odd Morita bimodule, given rank seven and noncommutativity for the other even part.

## Coverage and assumptions

| Paper | Results in Lean | Inputs and limits |
| --- | --- | --- |
| 1.1 and 10.1 | [`ranks_of_restriction`](Impl/ModuleRanks.lean) bounds the pair of ranks by the seven rows. [`Row.eq_of_based_iso`](Impl/Profiles.lean) and [`Row.eq_of_tensor_equivalence`](Impl/RankBounds.lean) separate them by the sum of simple dimensions. [`Row.card_invertibles`](Impl/DualRings.lean) counts their invertible simples. | [The spherical center calculation](Impl/Restriction.lean) now derives the fixed vector, dual rank, dominance, Gram, self-duality and indicator from the seven normalized S columns and all twists. The mixed overlap and based-ring separation are now proved. The small fibers are counted by [Theorem 1.1](Impl/MoritaClass.lean). [Rank eight at (2,0)](Impl/Restriction/EightIdentification.lean) and the [regular profile](Impl/Restriction/RegularColumns.lean) follow from the center data. All seven profiles are proved for the actual partners. |
| 1.2 | CatLib’s [`AreCategoricallyMoritaEquivalent.equivalentCenters`](../../CatLib/FusionCategory/Center/Morita.lean) gives braided equivalent centers from categorical Morita equivalence. | [Theorem 1.2](Impl/Comparison.lean) derives the center and X₆ coordinates from the principal presentation. The resulting rank-two comparison gives the equivalence with the dual even part. |
| 2.1 and 2.2 | [Nine normalized integral fixed vectors](Impl/FixedVectors.lean), [rank and commutativity from matrix blocks](Impl/DualRings.lean), [rank-two algebra criterion](Impl/RankTwo.lean) and [inequivalence from the odd generator](Impl/Exceptional.lean). | The [block decomposition](Impl/Restriction/Blocks.lean) is now proved. The exceptional based ring now follows from the center data. The [principal graph](Impl/PrincipalBased.lean) also identifies the based ring directly. The rank-two algebra criterion follows from the generator rules alone. |
| 3.1 | [Two obstructions on simple dimensions](Impl/Obstructions.lean), the [Fibonacci tensor square](../../CatLib/FusionCategory/FibonacciAction.lean) and [two-color component sizes and weights](../../CatLib/FusionRing/FibonacciAction/Braid.lean). | The [marked identification](Impl/Theorems.lean) uses the source data described above. |
| 4.1–4.3 | [Rank-two criterion from the exceptional dimensions](Impl/RankTwo.lean). For a separable algebra on 𝟙 ⊞ X₆, [`RankSixX6.rank_and_span`](Impl/RankSixX6.lean) proves rank six and the spanning statement after multiplication by three. | The latter uses the exceptional fusion and dimension data. The rank-eight transport and the implication from the separable algebra to Morita equivalence now follow from [the trace and restriction argument](Impl/Initial.lean) and the generator interchange proof. The converse is open. |
| 5 | [`AlgebraX6`](Impl/AlgebraX6.lean) checks the nonzero cap and all 19 unit and 525 trivalent coordinates. | The [separable algebra](Impl/ExceptionalAlgebras.lean) follows from the coordinate hypotheses. The individual contractions are checked in Lean. [The vertical path to vertex 1](Impl/Flat/X6/Cells.lean) verifies the necessary pairings. |
| 6.2–6.3 | [Rank 24 is precisely the regular module. Any two rank-12 modules are equivalent.](Impl/MinimumAlgebra.lean) [Rank-12 existence](Impl/Endpoint.lean) follows from a tensor functor realizing the endpoint parabolic. [The based-ring automorphisms](Impl/Symmetry.lean) are exactly the identity and endpoint reversal. | The passage from based symmetries to the Brauer–Picard group remains open. |
| 7.1 | [`theorem7_1_of_diagonals`](Impl/RankTwoUniqueness.lean) reconstructs a module equivalence in profile II. The [two-summand uniqueness theorem](../../CatLib/FusionCategory/TwoSummandAlgebra.lean) derives the nonzero unit channel from separability. | [The mixed rank-two calculation](Impl/MixedTwo.lean) uses a residue bound in place of the matrix search. The [categorical bound](Impl/Adjacent/Two.lean) discharges the fusion, dimension and trace hypotheses. |
| 7.2 | [`Diagram.rank_bound`](Impl/DiagramExtension.lean) proves the four-row identity and overlap bound of four for both extensions. The same file classifies the normalized scalar cocycles. | This uses the CHEVIE entries and twists. [The direct proof of exchange](Impl/Adjacent/TwistedFixed.lean) requires neither a crossed product nor its center data. |
| 8.1–8.3 | [`AlgebraX5`](Impl/AlgebraX5.lean) proves rank three of the 25 × 4 matrix and parametrizes every solution. [`RankSix.rank_of_algebra`](Impl/RankSix.lean) proves rank six for every separable multiplication with the prescribed carrier and fusion rules. | The polar form follows from the transported trivalents and cap. The rank-four conclusion uses overlap and a two-column dimension bound. [The shading test](Impl/MixedFour.lean) follows from the Gram identities and congruences modulo three. [Uniqueness in type I](Impl/FourActions.lean) uses the algebra coordinates. The rank-four count uses the endpoint reversal and rank-two existence. |
| 9.1 | [`RankTen.normalized_orbit`](Impl/RankTen.lean) gives a unique pair of sign changes for each solution of the 126 equations. The same file proves separability from a perfect pairing with the prescribed contraction. [The rank is ten](Impl/Actions/Algebra.lean) for any such separable algebra. [The dual is commutative of rank seven](Impl/Restriction/Blocks.lean) using the transported center. | The elementary interchanges supply the local path coefficients. [The algebra construction](Impl/Ten.lean) takes the binary vertices and the coordinates of their composites as input. It checks the 130 paths, constructs a connected separable multiplication and identifies its right module action. [Existence and uniqueness](Impl/Ten/Existence.lean) now follow from positivity and the generator rules using the mixed Gram argument. |
| 10.1 | [Both pivot Gram matrices](Impl/PivotGrams.lean) are evaluated from the scaled modular entries. [Dominance forces pivot support](Impl/SixSupport.lean). The cases [(0,3)](Impl/RankFifteen.lean) and [(0,1)](Impl/RankFifteenSecond.lean) exclude rank 15 by different arguments. | [`rank_pairs`](Impl/RankBounds.lean) spells out the required pivot data. The proof via Theorem 6.1 eliminates module rank 18 without the five-row calculation. |
| Appendix A | [The three trace sums](Impl/Traces.lean) evaluate to 3600, 7200 and 7200 after scaling by 60². [Complex evaluation](Impl/TraceValues.lean) connects the sums to [the braiding, rotation and equation (2)](Impl/Braiding.lean). Under the channel hypotheses a solution with prescribed nonzero cap exists exactly when the carrier admits a connected étale algebra. | The fusion coefficients from Verlinde’s formula, categorical trace formulas, identification of the central object and final Morita criterion are inputs or open steps. |
| Appendix B | The connection calculations are included in the external checks. | No Lean proof of the connection isomorphism is provided. |

## Reproduction

Run these commands at the CatLib root with the repository toolchain.

```sh
lake build papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Main
lake env lean Tests/MoritaClassification.lean
```

The second command checks examples and prints the axiom dependencies of the principal results. No external checkout or Python interpreter is needed to check the Lean proofs. The generated constants are inputs, and the Lean kernel checks the deductions about them.

A cold build is expensive. In one local run the final X₆ edge took about 26 minutes and the horizontal R18 check took about 55 minutes. The largest horizontal checks used more than 12 GB apiece. On a memory-constrained machine build these targets in sequence before the two commands above.

```sh
lake build papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X6Lift
lake build papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.R18Check
lake build papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X5Lift
lake build papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X6.Cells
lake build papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X5.Cells
```

To regenerate the coordinate files, obtain the [authors’ repository at the pinned revision](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/tree/06791ddc0b73d60a93c07a86489a0de0fbd4b919). With Python, NumPy and SymPy installed, replace `PATH_TO_SOURCE` with that checkout.

```sh
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/Horizontal/generate.py PATH_TO_SOURCE/certificates
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/Flat/generate.py PATH_TO_SOURCE
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/AlgebraX5/generate.py PATH_TO_SOURCE
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/AlgebraX6/generate.py PATH_TO_SOURCE
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/RankTen/generate.py PATH_TO_SOURCE
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/Ten/generate.py PATH_TO_SOURCE
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/Ten/generate_gauge.py PATH_TO_SOURCE
python -B papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Impl/Ten/generate_paths.py PATH_TO_SOURCE
```

All 14 programs in the [authors’ replay instructions](https://github.com/sebastienpalcoux/morita-fib-hecke-a3/blob/06791ddc0b73d60a93c07a86489a0de0fbd4b919/README.md#reproducing-the-calculations) also ran successfully as independent checks. Their success does not discharge any hypothesis in Lean.
