# CatLib coverage in TauCeti and PaperLib

Audit of the CatLib working tree on 8 December 2026, based on commit `67d2e2c`.

**TauCeti overlaps most closely with the foundations CatLib builds on. PaperLib reaches the categorical modularity criterion and the numerical Fibonacci and Ising data.** The source search found no upstream counterpart for the complete rank-two through rank-four classification theorems or for CatLib’s package of five intrinsic rank-three unitary realizations. The same fusion rules or S-matrix can occur with different twists, so identifying a unitary modular category requires more evidence than either calculation. [CatLib’s classification results](../papers/GrothendieckRings/README.md) · [Intrinsic unitary realizations](../CatLib/Models/RankThree/UnitaryRealizations.lean)

## Results integrated into CatLib

The inventory below records the December 8 comparison. The following integrations use the pinned
sources from that inventory and CatLib's own Lean toolchain and instances.

| Upstream development | CatLib result and scope |
| --- | --- |
| TauCeti C*-categories | The C*-identity proves adjoint isometry and detects zero morphisms. Composition with a unitary isomorphism on either side preserves the norm. The standard-duality proof uses the zero criterion. [CatLib norm lemmas](../CatLib/CategoryTheory/Dagger/Norm.lean) · [TauCeti][tcstar] |
| TauCeti spherical traces | For any specified pivot, equality of left and right traces on all endomorphisms is equivalent to invariance of the left trace under taking the dual morphism. The chosen spherical trace therefore respects duals, cyclic permutation and conjugation. [CatLib trace identities](../CatLib/TensorCategory/Pivotal/TraceIdentities.lean) · [TauCeti][tsphere] |
| PaperLib Müger centralizers | Right rigidity suffices for closure under subobjects, and left rigidity for closure under quotients. For a modular fusion category over a field, the tensor unit is the unique simple class centralizing all simples. The proof uses the unnormalized categorical S-matrix and the pivot belonging to the chosen ribbon. [Closure](../CatLib/CategoryTheory/Monoidal/Centralizer/Closure.lean) · [Modular criterion](../CatLib/Modular/Centralizer.lean) · [PaperLib][pmuger] |
| PaperLib Tambara–Yamagami family | For any numbering, the fusion rule satisfies CatLib's table laws. The group labels have FP dimension one, the distinguished label has FP dimension `√|A|`, and the global FP dimension is `2|A|`. There are explicit label equivalences with the Ising, cyclic-three, cyclic-four, Klein-four and cyclic-five catalog tables. [Table laws](../CatLib/Models/TambaraYamagami/Table.lean) · [Dimensions](../CatLib/Models/TambaraYamagami/Dimension.lean) · [Catalog](../CatLib/Models/TambaraYamagami/Catalog.lean) · [PaperLib][pty] |
| PaperLib scalar pentagon and gauges | For normalized input over a field the TY coefficients satisfy the admissible-channel pentagon exactly for a symmetric nondegenerate bicharacter and a scalar with `|A| τ² = 1`. Both cyclic signs satisfy it. The general gauge theorem applies to CatLib's multiplicity-free recoupling systems, including Fibonacci and Ising. For the Ising model, every associator entry agrees with the cyclic order-two formula in the positive gauge, including zero channels. Its Hadamard coefficient is exactly `cyclicTau 2 1`. The comparison uses the model order (unit, fermion, spin); the rank-three catalog uses (unit, spin, fermion). [Ising coefficient comparison](../CatLib/Models/Ising/TambaraYamagami.lean). These are based-ring and coefficient-level results. Constructing a tensor category for the general family and comparing it by a monoidal equivalence are further steps. [Pentagon criterion](../CatLib/Models/TambaraYamagami/Pentagon.lean) · [Gauge theorem](../CatLib/TensorCategory/Recoupling/Pentagon.lean) · [PaperLib][pty] |

### Multiplicities, subcategories and affine sl₂

| Pinned upstream development | Results available in CatLib |
| --- | --- |
| [TauCeti F- and R-symbols][tfs] | For a CatLib recoupling, restrict F and G to admissible paths to obtain mutually inverse matrices. The forward matrices determine the recoupling, including zero coefficients off support. Numerical R-matrices satisfy the multiplicity-indexed hexagons. For an actual categorical braiding, transporting arbitrary outgoing Hom bases by inverse precomposition gives the R-coordinates and both matrix hexagons. The intermediate bases can differ on each side. [Path matrices](../CatLib/FusionCategory/FusionMultiplicity/Symbols.lean) · [Numerical braidings](../CatLib/FusionCategory/FusionMultiplicity/BraidingSymbols.lean) · [Categorical coordinates](../CatLib/TensorCategory/Recoupling/HomCoordinates.lean) |
| [PaperLib fusion subcategories][psubcat] | The inclusion of a fusion-closed, dual-closed set of simple classes preserves cups, caps, mates and the chosen ribbon trace on every endomorphism. Its categorical S-matrix is the ambient principal block. Nonsingularity of that block is necessary and sufficient for modularity and yields a CatLib modular fusion category on the supported objects. The ambient ribbon need only be premodular. [Categorical restriction](../CatLib/FusionCategory/ClosedSimpleRibbon.lean) |
| [PaperLib Kac–Peterson formulas][pkp] and [affine sl₂][paff] | Every level, including zero, has a fusion table satisfying CatLib's based-ring laws. Nonsingular multiplicative characters detect associativity in general. Sine orthogonality, Verlinde inversion, twist balancing and the spectral FP dimensions use CatLib's existing BK sine matrix. The even subtable inherits the based-ring laws at every level. At odd level its S-block is nonsingular and its global FP dimension is half the full value. [Verlinde](../CatLib/Modular/SlTwo/Verlinde.lean) · [Full table](../CatLib/Modular/SlTwo/Table.lean) · [Even table](../CatLib/Modular/SlTwo/EvenFusion.lean) |
| Low-rank identifications | Eleven public table equalities connect the full and even affine rules to the rank-three through rank-six catalogs. At level three the even fusion coefficients, all four S entries and both twists agree with the Fibonacci model. At level two the spin twist is the cube of the chosen Ising spin twist and provably differs from it, while the relabeled S agrees. [Catalog label permutations](../CatLib/Models/SlTwo/Catalog.lean) · [Phase comparisons](../CatLib/Modular/SlTwo/LowLevels.lean) |

The affine results above concern fusion rules and numerical modular invariants. PaperLib also constructs the positive-level semisimplified Temperley–Lieb category. Porting that construction would require its quotient, Jones–Wenzl objects and semisimplicity proofs. The Fibonacci comparisons here identify the indicated invariants. A braided equivalence to the Temperley–Lieb realization and a general reconstruction from numerical R-symbols are separate categorical results.

Run `lake env lean Tests/UpstreamIntegration.lean` after `lake build` to check downstream uses and
the transitive axioms of the principal new results. The client accepts `propext`,
`Classical.choice` and `Quot.sound`. Numerical comparisons from the original audit are in
[UpstreamCoverage.lean](../Tests/UpstreamCoverage.lean).

## What was checked

| Source | Snapshot | Scope |
| --- | --- | --- |
| CatLib | `67d2e2c` plus working-tree changes, Lean 4.35.0 | All **842** files under `CatLib/`, including the untracked invertible-indicator module. Their Lean indexes record **5,163** distinct source-located names, of which **4,426** are non-private. The committed baseline has 841 files and 5,161 names. |
| TauCeti | [`f98bd9c3`][troot], Lean 4.37.0-rc1 | All **62,449** Lean source files under `TauCeti/`. |
| PaperLib | [`e40841e3`][proot], Lean 4.36.0 | All **84,018** Lean source files under `PaperLib/`. Its [manifest][pmanifest] pins TauCeti at `d91980bd`. |
| Formal Papers | [Formalization Atlas][atlas], 7 December snapshot | **24,205** cataloged works in the separate year repositories. Checked work titles, authors and identifiers, the literature-reference index, and selected related paper sources. |

The CatLib umbrella reaches 599 of the 842 subject files. The scan included the other 243 as well. CatLib has zero direct imports from either upstream library. The comparisons below use source statements, hypotheses and constructions. This initial inventory used source comparison. The integration table above records subsequent compiled proofs. [CatLib package](../lakefile.toml)

## Where the mathematics overlaps

| CatLib subject | Upstream evidence | Scope of the match |
| --- | --- | --- |
| Dagger and C*-category | [TauCeti dagger][tdagger] · [TauCeti C*-category][tcstar] · [PaperLib dagger][pdagger] | TauCeti has the same four dagger laws, Banach Hom spaces, composition bound, C*-identity and positive endomorphism square. CatLib carries the Hom norms inside its class. TauCeti takes them as parameters and derives the norm equality. PaperLib’s own dagger class extends the underlying category. [CatLib dagger](../CatLib/CategoryTheory/Dagger.lean) |
| Tensor and fusion hierarchy | [PaperLib fusion predicate][pfusion] · [TauCeti semisimple Grothendieck ring][tgroth] | PaperLib’s `IsFusionCategory` assumes ambient structures and combines finite semisimplicity with a scalar unit. This corresponds most closely to CatLib’s `IsFusionCategory` predicate on fixed structures. CatLib’s single `[FusionCategory k C]` binder also supplies the underlying Mathlib structures and definitionally matching inheritance paths. [CatLib hierarchy](../CatLib/TensorCategory/Basic.lean) |
| Pivotal, spherical and ribbon traces | [TauCeti pivot][tpivot] · [spherical trace][tsphere] · [ribbon constructions][tribbon] | TauCeti imposes trace equality on **every endomorphism** and proves invariance of dimension under duality. Its spherical condition is a predicate on a chosen pivot. CatLib’s class selects the pivot too, and exposes comparison with an explicit ribbon trace. [CatLib pivotal hierarchy](../CatLib/TensorCategory/Pivotal/Hierarchy.lean) |
| Fusion coefficients, FP dimension and the center | [TauCeti fusion coefficients][tgroth] · [FP dimension][tfp] · [TauCeti induction][tcenter] · [PaperLib induction][pcenter] | Both libraries construct the right adjoint to the center forgetful functor. TauCeti also has the positive FP character and spectral-radius results. Its fusion coefficients use `Hom(S ⊗ T, U)` and index inputs by matrix row. CatLib uses `Hom(U, S ⊗ T)` and indexes inputs by column. Reuse must identify the multiplicities and transpose the matrix convention. [CatLib coefficients](../CatLib/FusionCategory/Grothendieck/Grothendieck.lean) · [adjunction](../CatLib/FusionCategory/Center/Induction.lean) |
| Squared norms and Frobenius–Schur indicators | [TauCeti squared norms][tsq] · [higher indicators][tind] · [second indicator on simples][tind2] | Both have independence of squared norm from the double-dual identification and the second-indicator alternatives on simples. TauCeti defines the positive-degree indicator by rotation trace. CatLib additionally relates higher rotations to positive and inverse twist powers of central induction. [CatLib higher trace formulas](../CatLib/FusionCategory/Indicators/HigherIndicator.lean) |
| Modularity and Verlinde data | [PaperLib categorical S-matrix][pmod] · [Verlinde algebra][pverl] | PaperLib’s `IsModularCategory` requires the determinant of the categorical Hopf-link matrix to be nonzero. Its numerical `ModularFusionRing` has separate labels, dimensions, twists and S. CatLib also distinguishes numerical data from a categorification witness, with an inverse-twist convention in that witness and a dual-label convention for the BK matrix. [CatLib categorification](../CatLib/Modular/Categorification.lean) · [BK convention](../CatLib/Modular/HopfLink.lean) |
| Pointed models and recoupling | [TauCeti twisted graded objects][tvec] · [F-symbols][tfs] · [PaperLib Tambara–Yamagami rules][pty] | TauCeti constructs cocycle-twisted graded categories and develops associativity and braiding coordinates with multiplicity indices. PaperLib proves Tambara–Yamagami fusion rules and pentagon identities. These supply ingredients for CatLib’s concrete models. The five complex-linear strong monoidal equivalences and the Hom-space norms require additional arguments. [CatLib unitary representatives](../CatLib/Models/RankThree/UnitaryRealizations.lean) |
| Finite Hopf algebras | [TauCeti group-algebra integral][tint] · [PaperLib finite dual][pdual] | TauCeti’s two integral lemmas give exactly CatLib’s assertion that the sum of all group elements is a two-sided integral, over a commutative semiring. PaperLib’s `toDualTensor_comul_apply` and CatLib’s `comul_eval` both give $(\Delta f)(a,b)=f(ab)$ for the finite dual of an arbitrary algebra over a field. [CatLib integral](../CatLib/HopfAlgebra/GroupAlgebraIntegral.lean) · [finite dual](../CatLib/HopfAlgebra/FiniteDualCoalgebra.lean) |
| Unitary representations and Verma modules | [TauCeti invariant complements][tunitrep] · [TauCeti Verma module][tverma] · [PaperLib Smith algebra][pverma] | The orthogonal-complement proof of finite-dimensional unitary complete reducibility agrees, with TauCeti allowing real or complex scalars. For Verma modules, TauCeti proves the universal mapping property for a split Cartan and positive nilradical. CatLib’s lift and uniqueness allow two arbitrary Lie subalgebras satisfying the generator conditions. PaperLib has the analogous quotient for a Smith algebra. [CatLib unitary representations](../CatLib/RepresentationTheory/Unitary.lean) · [Verma construction](../CatLib/LieTheory/HighestWeight/VermaModule.lean) |
| Conformal blocks and sewing | [PaperLib four-point Virasoro series][pblocks] · [TauCeti rigid sewing][tsew] | PaperLib computes coefficients of a Virasoro conformal-block series. CatLib identifies the dual of Lie coinvariants with an annihilator. TauCeti proves an evaluation identity for gluing functionals. CatLib’s surface sewing dimension formula starts with a specified gluing isomorphism. These are distinct statements. [CatLib coinvariants](../CatLib/ConformalBlocks/Coinvariants.lean) · [surface blocks](../CatLib/ModularFunctor/SurfaceBlocks.lean) |

## Exact comparisons of fusion tables

**At least 30 of CatLib’s 100 listed rank-two through rank-six tables have the same structure constants as explicit PaperLib formulas.** A standalone Lean client checks each label map is injective and compares every ordered triple, for **3,698 coefficient equalities**. It evaluates the formulas from the pinned upstream sources on the local toolchain. For the even-spin examples the target labels are all the even weights in the alcove. The client also proves the alcove bound and closure of the even sector directly from the triangle and parity conditions. [Runnable Lean checks](../Tests/UpstreamCoverage.lean) · [pointed coefficients][ppointed] · [Fibonacci coefficients][pfibrule] · [level-`k` coefficients][psl2] · [Tambara–Yamagami coefficients][ptyrule] · [product coefficients][pprule]

| Rank | Matched / listed | Verified rows |
| --- | ---: | --- |
| 2 | **2 / 2** | Pointed and Fibonacci |
| 3 | **4 / 5** | Pointed, Ising, `repS3` and the even part of $SU(2)_5$. The even $E_6$ row was outside these matches. |
| 4 | **7 / 15** | Klein four, cyclic four, Fibonacci times $C_2$, Fibonacci squared, adjoint $SU(2)_6$ and $SU(2)_7$, and Tambara–Yamagami for $C_3$ |
| 5 | **6 / 17** | `vecC5`, `su2Level4`, `adjointSU2Level8`, `adjointSU2Level9`, `tyC4`, `tyKlein` |
| 6 | **11 / 61** | `m1_6`, `m1_7`, `m1_11`, `m1_20`, `m1_21`, `m1_23`, `m1_24`, `m1_34`, `m1_36`, `m1_37`, `m1_38` |

For example, PaperLib constructs a categorical modular realization of Fibonacci times semion. Its ring is CatLib’s rank-four `fibonacciTimesC2` row in the ordered basis `(1,1), (1,s), (τ,s), (τ,1)`. Conversely, the rank-three `repS3` match uses the **even coefficients at level four**. That computation identifies a based ring and supplies no tensor equivalence with $\mathrm{Rep}(S_3)$. Each counted row has one certificate, even when more than one description is possible. [PaperLib realization][pfibsem] · [CatLib rank-four rows](../CatLib/Models/RankFour/Catalog.lean)

Run `lake env lean Tests/UpstreamCoverage.lean` after building CatLib. The client elaborates the local tables and the transcribed coefficient formulas. The upstream categorical constructions are checked here by source inspection.

## What the unitary and rank results cover

CatLib’s `UFC` packages a fusion category, a C*-structure on its own morphisms and a dagger-compatible tensor product with unitary constraints. On every simple object, a given exact pairing can be rescaled to a standard solution. Its `UMTC` additionally identifies the positive standard trace with the chosen ribbon and requires nonsingular S. The audit located several of these ingredients upstream and no single checked interface supplying this combination. [CatLib UFC](../CatLib/TensorCategory/Unitary/Basic.lean) · [standard solutions](../CatLib/TensorCategory/Unitary/SimpleStandardSolution.lean) · [UMTC](../CatLib/TensorCategory/Unitary/Modular.lean)

**Fibonacci.** PaperLib defines the Fibonacci modular fusion ring, evaluates the unnormalized matrix as `[[1, φ], [φ, −1]]`, and proves `τ² = 1 + τ`. Its positive-level $\mathfrak{sl}_2$ construction and restriction theorem also give a spherical ribbon realization of the Fibonacci data. The separate Aboumrad paper constructs a Fibonacci anyon system and a spherical ribbon category and computes unitary braid matrices. CatLib identifies the ribbon on its intrinsic graded Hilbert representative under a complex-linear strong monoidal equivalence. Its standard pairings compute the ribbon trace on every endomorphism of each simple line. [PaperLib matrix][pfibs] · [fusion rule][pverl] · [modular realization][paff] · [Fibonacci restriction][pfibcat] · [Aboumrad formalization][abou] · [CatLib comparison](../CatLib/Models/Fibonacci/StandardDuality.lean)

**Ising.** PaperLib’s level-two `sl₂` matrix has the same entries as CatLib’s unnormalized S after exchanging the spin and fermion positions. This example has spin twist $e^{3\pi i/8}$. The separate $M(3,4)$ Virasoro fusion ring gives CatLib’s spin twist $e^{\pi i/8}$ from conformal weight $1/16$. The distinction matters even though both give $S^2=4I$. The search found no upstream comparison identifying CatLib’s dagger, positive standard solution and chosen ribbon on one Ising Hilbert category. [PaperLib level-two matrix][pisings] · [minimal-model twist][ptwist] · [conformal weight][pweight] · [CatLib Ising ribbon](../CatLib/Models/Ising/UnitaryModular.lean)

**Rank classifications.** Neither shared library yielded the universal based-ring classification for arbitrary complex fusion categories of ranks two, three or four, or the five rank-three UFC representatives together with their equivalences. PaperLib does realize another individual row at the level of modular data and a spherical ribbon category. Its even-spin restriction at level five gives the adjoint $SU(2)_5$ family. [Even-spin realization][peven]

The search also found no counterpart for CatLib’s seventeen rank-five and sixty-one rank-six registry tables and their verified bounds as collections. CatLib proves rank-four exhaustion into fifteen rows. Categorical realization of all fifteen rows remains open locally. The rank-five and rank-six bounds quantify over their registries, with general exhaustion also open locally. [Exact local proof scope](../papers/GrothendieckRings/README.md) · [Rank-four theorem](../papers/GrothendieckRings/Rank4/Classification.lean)

**Proof assumptions.** PaperLib distinguishes named mathematical axioms from declarations proved using the ordinary Lean foundations. For example, `exists_positive_pivotalCategory_of_isWeaklyIntegral` is declared as a `megatheorem`, and its spherical uniqueness corollary uses it. That dependency matters when comparing proofs of pseudo-unitarity or sphericality. [PaperLib source][ppillar] · [repository policy][proot]

## Coverage of the original texts

The PaperLib literature index links **193** distinct shared modules to EGNO (two bibliography keys), **58** to Bakalov–Kirillov, and **7** to Kirillov’s Lie book. Their union is **226** modules. The seven Kirillov references occur in scattering-diagram modules. These counts measure citations. Searching the 24,205 work records found **0 of the 3 books** and **0 of the 5 Palcoux papers** as separately cataloged formalizations. Searches for the earlier Ostrik rank-two and pivotal rank-three classification papers by title and identifier also yielded no catalog entry. Related mathematics appears under other titles, as in Aboumrad’s paper. [Literature index][literature] · [formalized works catalog][atlas]

Four Kirillov entries marked *statement only* in the local reader already have substantive proofs in TauCeti. The names below identify what a future port would have to connect.

| Reader entry | TauCeti proof |
| --- | --- |
| 5.11, filtered PBW basis | [`Module.Basis.pbwBasis` and its filtration criterion][tpbw] |
| 5.12, associated graded enveloping algebra | [`pbwAssociatedGradedEquiv`][tgr] |
| 8.34, Weyl character formula | [`formalCharacter_mul_weylDenominator_eq_weylNumerator`][tchar] |
| 8.40, Weyl dimension formula | [`finrank_eq_prod_coweightPairing_div`][tdim] |

The local statements use CatLib’s filtration, characters and weight data. The comparison establishes availability of the mathematical results upstream. [Kirillov chapter 5](../books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Reading/Chapter05.lean) · [chapter 8](../books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Reading/Chapter08.lean)

## How to interpret the search

The [module name screen](upstream-name-screen.csv) has one row per CatLib subject file. For each non-private local name, the screen compares its last component with names written in upstream Lean declaration commands, including private upstream lemmas. This is a source-text index and can miss declarations introduced by macros or unusual syntax. It keeps case-sensitive spellings of at least eight characters that occur in at most ten upstream modules in that library. The strongest candidate shares at least two distinct retained spellings with the local file. Ties use the smallest sum of upstream module frequencies and then the module path. This screen produced paired candidates for **31** CatLib files in TauCeti and **34** in PaperLib, **48** distinct local files in their union. For example, `leftTrace` and `rightTrace` lead to the actual pivotal-trace module. Shared `pureTensor` lemma names also pair graded vector spaces with an integrable-cone tensor module. A blank candidate means no pair passed the rules. An alternate name can hide an exact theorem, as the group-algebra integral example shows.

Separately, the audit searched upstream paths, declarations and source text for mathematical names and variants, then inspected the linked statements for matching quantifiers, conventions, constructions and proof assumptions. The classification searches included rank words and numerals, paper identifiers, formal codegrees, sphericalization, higher indicators and model names. The results above report the matches established and the endpoints the search did not locate. A semantic percentage would require classifying the local statements individually, including their assumptions and conclusions.

[troot]: https://github.com/TauCetiProject/TauCeti/tree/f98bd9c3c208db35fc8f57a4d28b8c152fb83008
[proot]: https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94
[pmanifest]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/lake-manifest.json
[atlas]: https://google-deepmind.github.io/formal-papers/
[literature]: https://google-deepmind.github.io/formal-papers/data/lit_works.json
[abou]: https://github.com/google-deepmind/formal-papers-2022/tree/d343daaa9e0175b64d7e7866e28c54f56cff8470/arxiv/2212.00831
[tdagger]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Dagger/Basic.lean#L39
[tcstar]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Analysis/CStarAlgebra/Category/Basic.lean#L82
[pdagger]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/Dagger/Basic.lean
[pfusion]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/Monoidal/FusionCategory.lean#L109
[tgroth]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Semisimple/GrothendieckRing.lean#L251
[tpivot]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Pivotal/Basic.lean#L76
[tsphere]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Pivotal/Spherical.lean#L75
[tribbon]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Pivotal/Ribbon/Basic.lean
[tfp]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Semisimple/FrobeniusPerron.lean#L133
[tcenter]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Center/Induction/Adjunction.lean#L395
[pcenter]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/FusionCategory/CenterAdjunction.lean
[tsq]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Pivotal/SquaredNorm.lean#L191
[tind]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Pivotal/FrobeniusSchur/Basic.lean#L296
[tind2]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Pivotal/FrobeniusSchur/Simple.lean#L117
[pmod]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/ModularCategory.lean#L113
[pverl]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/VerlindeAlgebra.lean#L1373
[tvec]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/GradedObject/VecTwisted.lean
[tfs]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/FSymbols/Defs.lean#L92
[pty]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/Monoidal/TambaraYamagami.lean
[tint]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Algebra/HopfAlgebra/Integral/MonoidAlgebra.lean#L73
[pdual]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Algebra/Coalgebra/FiniteDual.lean#L343
[tunitrep]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/RepresentationTheory/Continuous/InvariantComplement.lean#L241
[tverma]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Algebra/Lie/HighestWeight/Verma.lean#L234
[pverma]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Algebra/Algebra/SmithAlgebra/Verma.lean#L513
[pblocks]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Algebra/Virasoro/ConformalBlock.lean#L1203
[tsew]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/CategoryTheory/Monoidal/Rigid/Sewing.lean#L76
[pfibs]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/FusionSubcategory.lean#L783
[pisings]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Algebra/Virasoro/UnitaryFusionRing.lean#L982
[ptwist]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Algebra/Virasoro/UnitaryFusionRing.lean#L382
[pweight]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Algebra/Virasoro/MinimalModel.lean#L317
[ppillar]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/Monoidal/FusionCategory/StructurePillars.lean#L90
[tpbw]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Algebra/Lie/UniversalEnveloping/PBW/Basis.lean
[tgr]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Algebra/Lie/UniversalEnveloping/PBW/Injective.lean#L213
[tchar]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Algebra/Lie/HighestWeight/Weyl/Character.lean#L350
[tdim]: https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Algebra/Lie/HighestWeight/Weyl/Dimension.lean#L134
[paff]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/AffineSl2Modularity.lean#L874
[peven]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/FusionSubcategory.lean#L987
[pfibcat]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/FusionSubcategory.lean#L995
[psl2]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/AffineSl2Modularity.lean#L43
[pfibrule]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/ModularCategory.lean#L1296
[ptyrule]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/Monoidal/TambaraYamagami.lean#L127
[pprule]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/ModularCategory.lean#L731
[pfibsem]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/DeligneRealization.lean#L509
[ppointed]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/ModularCategory.lean#L1127

[pmuger]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/FusionCategory/MugerCentralizer.lean
[psubcat]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/FusionSubcategory.lean
[pkp]: https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/CategoryTheory/ModularTensorExtension/KacPeterson.lean
