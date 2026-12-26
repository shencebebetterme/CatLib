# 113 papers on fusion categories, modularity and categorical constructions

The [52-paper expansion plan](Expansion.md) tracks new work beyond this thematic selection.

[All papers by date](../../papers/README.md) · [Definitions and theorem audit](../../CatLib/TwoCategory/Audit/README.md) · [Lean proof inventory](Proofs.md) · [All Lean imports](../../papers.lean) · [How to check the proofs](#checking-the-proofs) · [Research areas in CatLib](../../README.md#browse-definitions-and-theorems)

**Entries 109–113** connect [higher traces to four-dimensional state sums](StateSum.md). Continue from [Douglas–Reutter](Higher.md#p87) to the [categorical partition function](StateSum.md#p111) and the [pointed invariant](StateSum.md#p112).

The selection follows six problems in CatLib. Which fusion rules can be realized? How much of a modular category can be recovered from its invariants? How do centers, extensions and condensation change a category? Which algebraic structures can we recover from a tensor category and its fiber functor? What can a generator or the tensor unit tell us about a fusion 2-category? How do higher traces give an invariant of a four-dimensional triangulation? I prioritized results that support several later arguments, supply a general construction or give an obstruction usable in classification. The numbers give a thematic reading order. Influence is a judgment about these research problems, without a citation-count ranking.

**How to read the list.** Follow a paper title to the source and its number to the statement, hypotheses, proof files and limits of coverage. The last column names the result one can use in Lean. Each entry has at least one checked theorem or construction. The [proof inventory](Proofs.md) distinguishes new declarations from earlier results. Some are categorical forms of results from conformal field theory. Others cover a special case or one implication. Neither the presence of a paper nor a successful axiom audit implies that all its main theorems have been formalized.

## Where to start

| Research question | Suggested route |
| --- | --- |
| Can a multiplication table come from a modular category? | [Verlinde inversion](Modular.md#p01) → [codegrees](Fusion.md#p32) → [Schur tests](Fusion.md#p36) → [rank-finiteness](Modular.md#p13) |
| How can I recognize the same category in different presentations? | [Module categories](Morita.md#p14) → [Morita equivalence and centers](Fusion.md#p29) → [pointed centers](Morita.md#p22) → [twisted doubles](Morita.md#p24) |
| What determines the modular representation? | [Indicators and exponents](Modular.md#p09) → [congruence level](Modular.md#p10) → [Galois action](Modular.md#p12) |
| How do I compute Davydov–Yetter cohomology? | [Comonad resolutions](Fusion.md#p34) → [relative Ext and products](Fusion.md#p35) → [deformations](Fusion.md#p38) |
| How do I build new examples? | [Graded extensions](Fusion.md#p30), [local modules](Morita.md#p19), [condensation](Morita.md#p26) and [semisimplification](Foundations.md#p49) give four approaches. |
| Which low-rank fusion rings survive the categorical constraints? | [Rank two](Classification.md#p51) → [rank three](Classification.md#p52) → [rank four with a dual pair](Classification.md#p53) → [rank-two modular data](Classification.md#p57) |
| How does a group action change the category? | [Stabilizer representations](Symmetry.md#p61) → [de-equivariantization](Symmetry.md#p62) → [modularity after gauging](Symmetry.md#p63) → [dimension change](Symmetry.md#p64) |
| What can I compute on a surface? | [Handle insertion](Topology.md#p66) → [torus action](Topology.md#p67) → [involution trace](Topology.md#p68) → [surgery normalization](Topology.md#p70) |
| When do representations determine an algebra? | [Pointed presentations](Reconstruction.md#p71) → [quasi-fiber reconstruction](Reconstruction.md#p75) → [rigidity criterion](Reconstruction.md#p78) |
| What does a fusion 2-category recover from its objects? | [Condensations](Higher.md#p86) → [simple objects](Higher.md#p87) → [generators](Higher.md#p88) → [loops](Higher.md#p89) → [delooping](Higher.md#p90) |
| How does an algebra determine a module 2-category? | [Algebras in 2Vect](HigherAlgebra.md#p92) → [internal ends](HigherAlgebra.md#p91) → [higher Morita theory](HigherAlgebra.md#p93) |
| What can the double crossing detect? | [Braided coherence](HigherCenters.md#p95) → [higher centers](HigherCenters.md#p94) → [transparent objects and the framed pairing](HigherCenters.md#p98) |
| Which stabilizers survive a twist? | [Graded objects](PointedHigher.md#p101) → [2-representations](PointedHigher.md#p102) → [the Klein four calculation](../../CatLib/TwoCategory/Pointed/Pattern.lean) |
| Can a condensation leave only 2Vect? | [Braided module categories](HigherCondensation.md#p99) → [holonomy and local loops](HigherCondensation.md#p100) → [Fibonacci and super vector spaces](../../CatLib/TwoCategory/Local/Examples.lean) |
| When do unit loops recover the full bicategory? | [Components and dimensions](Structural.md#p105) → [connected reconstruction](Structural.md#p106) → [graded extensions](Structural.md#p107) |
| How does a 4-cocycle determine a partition function? | [Higher traces](StateSum.md#p109) → [10j maps](StateSum.md#p111) → [bistellar invariance](StateSum.md#p112) → [boundary states](StateSum.md#p113) |

The fifteen guides contain dependency diagrams. The arrows below indicate mathematical uses across guides.

```mermaid
flowchart LR
  D["Pivots, duality and centers"] --> I["07–10 · Indicators and congruence"]
  D --> T["48–49 · Trace quotients"]
  P["14–16 · Modules and balanced products"] --> M["29 · Morita equivalence"]
  P --> L["18–21, 26 · Local modules and Witt classes"]
  M --> E["30 · Extensions"]
  A["01–06 · Modular data and arithmetic"] --> R["13 · Rank-finiteness"]
  O["34–38 · Cohomology, deformations and obstructions"] --> F["27 · Rigidity and finiteness"]
  F --> R
  F --> C["51–57 · Classification and dimension"]
  E --> G["58–64 · Group actions and gauging"]
  A --> V["65–70 · Surface blocks and surgery"]
  D --> H["71–80 · Reconstruction and Hopf algebras"]
  M --> B["81–90 · Bicategories and fusion 2-categories"]
  B --> HA["91–93 · Algebras and higher Morita theory"]
  HA --> HC["94–98 · Higher centers and braidings"]
  HC --> AC["99–100 · Higher anyon condensation"]
  L --> AC
  G --> PT["101–104 · Pointed 2-categories and finite gauge theories"]
  AC --> PT
  O --> PT
  D --> HC
  HA --> ST["105–108 · Structure, extensions and rigidity"]
  PT --> ST
  HC --> ST
  ST --> Z["109–113 · Higher traces and four-dimensional state sums"]
  PT --> Z
  B --> Z
```

## 01–13 · Modularity, indicators and finiteness

[Proof guide](Modular.md) · [Client tests](../../Tests/InfluentialModular.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [01](Modular.md#p01) · [Lean](../../papers/P1988_Verlinde_FusionRulesAndModularTransformations/Main.lean) | Erik Verlinde, [Fusion rules and modular transformations in 2D conformal field theory](https://doi.org/10.1016/0550-3213(88)90603-7) | Diagonalize fusion matrices and recover multiplicities from the categorical S-matrix. |
| [02](Modular.md#p02) · [Lean](../../papers/P1988_Vafa_ClassificationOfConformalTheories/Main.lean) | Cumrun Vafa, [Toward classification of conformal theories](https://doi.org/10.1016/0370-2693(88)91603-6) | Prove finite order of simple twists and, in the modular case, of the multiplicative central charge. |
| [03](Modular.md#p03) · [Lean](../../papers/P2002_Muger_StructureOfModularCategories/Main.lean) | Michael Müger, [On the Structure of Modular Categories](https://arxiv.org/abs/math/0201017v1) | Split off a modular subcategory and iterate to a finite product of primes over an algebraically closed field in any characteristic. |
| [04](Modular.md#p04) · [Lean](../../papers/P2016_Shimizu_NondegeneracyConditions/Main.lean) | Kenichi Shimizu, [Non-degeneracy conditions for braided finite tensor categories](https://arxiv.org/abs/1602.06534v2) | Prove all four nondegeneracy conditions equivalent and establish both Müger centralizer formulas for braided finite tensor categories over algebraically closed fields. |
| [05](Modular.md#p05) · [Lean](../../papers/P2002_Etingof_VafaTheorem/Main.lean) | Pavel Etingof, [On Vafa's theorem for tensor categories](https://arxiv.org/abs/math/0207007v1) | Prove quasi-unipotence of the Casimir and double braiding, and bound modular twist periods by the global dimension. |
| [06](Modular.md#p06) · [Lean](../../papers/P1994_Coste_Gannon_GaloisSymmetry/Main.lean) | A. Coste and T. Gannon, [Remarks on Galois symmetry in rational conformal field theories](https://doi.org/10.1016/0370-2693(94)91226-2) | Compute signed Galois permutations and the resulting parity constraint on modular invariants. |
| [07](Modular.md#p07) · [Lean](../../papers/P1996_Bantay_FrobeniusSchurIndicator/Main.lean) | Peter Bantay, [The Frobenius–Schur indicator in Conformal Field Theory](https://arxiv.org/abs/hep-th/9610192v2) | Express the second indicator of a simple object in terms of fusion coefficients and twists. |
| [08](Modular.md#p08) · [Lean](../../papers/P2005_Ng_Schauenburg_HigherIndicators/Main.lean) | Siu-Hung Ng and Peter Schauenburg, [Higher Frobenius–Schur Indicators for Pivotal Categories](https://arxiv.org/abs/math/0503167v2) | Prove periodicity of pivotal rotation and integrality properties of its traces. |
| [09](Modular.md#p09) · [Lean](../../papers/P2006_Ng_Schauenburg_IndicatorsAndExponents/Main.lean) | Siu-Hung Ng and Peter Schauenburg, [Frobenius–Schur Indicators and Exponents of Spherical Categories](https://arxiv.org/abs/math/0601012v3) | Relate indicators to induction into the center and characterize the exponent using all objects. |
| [10](Modular.md#p10) · [Lean](../../papers/P2008_Ng_Schauenburg_CongruenceSubgroups/Main.lean) | Siu-Hung Ng and Peter Schauenburg, [Congruence Subgroups and Generalized Frobenius–Schur Indicators](https://arxiv.org/abs/0806.2493v3) | Identify the exact congruence level of the linear center action and the projective modular action. |
| [11](Modular.md#p11) · [Lean](../../papers/P2001_Bantay_KernelOfModularRepresentation/Main.lean) | Peter Bantay, [The kernel of the modular representation and the Galois action in RCFT](https://arxiv.org/abs/math/0102149v2) | Compute the intersection of the kernel with Γ₁(N) at the twist level. |
| [12](Modular.md#p12) · [Lean](../../papers/P2012_Dong_Lin_Ng_CongruenceProperty/Main.lean) | Chongying Dong, Xingjun Lin and Siu-Hung Ng, [Congruence Property In Conformal Field Theory](https://arxiv.org/abs/1201.6644v7) | Prove squared Galois symmetry for centers and for ratios of twists in the general modular case. |
| [13](Modular.md#p13) · [Lean](../../papers/P2013_BruillardEtAl_RankFiniteness/Main.lean) | Paul Bruillard, Siu-Hung Ng, Eric C. Rowell and Zhenghan Wang, [Rank-finiteness for modular categories](https://arxiv.org/abs/1310.7050v3) | Prove the categorical Cauchy theorem and finiteness at bounded rank up to complex ribbon equivalence. |

## 14–26 · Module categories, centers and condensation

[Proof guide](Morita.md) · [Client tests](../../Tests/InfluentialMorita.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [14](Morita.md#p14) · [Lean](../../papers/P2001_Ostrik_ModuleCategories/Main.lean) | Viktor Ostrik, [Module categories, weak Hopf algebras and modular invariants](https://arxiv.org/abs/math/0111139v1) | Realize indecomposable semisimple module categories by connected separable algebras in the fusion case. |
| [15](Morita.md#p15) · [Lean](../../papers/P2018_Douglas_SchommerPries_Snyder_BalancedTensorProduct/Main.lean) | Christopher L. Douglas, Christopher Schommer-Pries and Noah Snyder, [The balanced tensor product of module categories](https://arxiv.org/abs/1406.4204v3) | Construct finite balanced products for right exact actions, compute Hom spaces of exterior pairs and prove exactness of induced functors. |
| [16](Morita.md#p16) · [Lean](../../papers/P2010_Davydov_CentreOfAnAlgebra/Main.lean) | Alexei Davydov, [Centre of an algebra](https://arxiv.org/abs/0908.1250v2) | Construct the full center of an algebra and prove invariance under module equivalence. |
| [17](Morita.md#p17) · [Lean](../../papers/P2001_Muger_QuantumDouble/Main.lean) | Michael Müger, [From subfactors to categories and topology II. The quantum double of tensor categories and subfactors](https://arxiv.org/abs/math/0111205v1) | Construct the modular center and compute its dimension and both Gauss sums over any algebraically closed field with nonzero categorical dimension. |
| [18](Morita.md#p18) · [Lean](../../papers/P2001_Schauenburg_MonoidalCenterAndBimodules/Main.lean) | Peter Schauenburg, [The monoidal center construction and bimodules](https://doi.org/10.1016/S0022-4049%2800%2900040-2) | Compare the center with the center of bimodules by faithfully flat descent, and identify the center of right modules with local modules over a commutative central algebra. |
| [19](Morita.md#p19) · [Lean](../../papers/P2001_Kirillov_Ostrik_McKayCorrespondence/Main.lean) | Alexander Kirillov Jr. and Viktor Ostrik, [On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories](https://arxiv.org/abs/math/0101219v3) | Prove modularity, both branching identities and compatible normalizations for twist-free rigid algebras. |
| [20](Morita.md#p20) · [Lean](../../papers/P2010_DavydovEtAl_WittGroup/Main.lean) | Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik, [The Witt group of non-degenerate braided fusion categories](https://arxiv.org/pdf/1009.2117#page=23) | Prove existence and uniqueness of the completely anisotropic representative of a Witt class. |
| [21](Morita.md#p21) · [Lean](../../papers/P2011_Davydov_Nikshych_Ostrik_StructureOfWittGroup/Main.lean) | Alexei Davydov, Dmitri Nikshych and Victor Ostrik, [On the structure of the Witt group of braided fusion categories](https://arxiv.org/abs/1109.5558v1) | Construct the homomorphism from the Witt group to the super-Witt group by adjoining sVec. |
| [22](Morita.md#p22) · [Lean](../../papers/P2010_DrinfeldEtAl_BraidedFusionCategoriesI/Main.lean) | Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik, [On braided fusion categories I](https://arxiv.org/abs/0906.0620v3) | Recognize pointed centers by a self-centralizing Tannakian subcategory. |
| [23](Morita.md#p23) · [Lean](../../papers/P2009_Gelaki_Naidu_Nikshych_CentersOfGradedFusionCategories/Main.lean) | Shlomo Gelaki, Deepak Naidu and Dmitri Nikshych, [Centers of graded fusion categories](https://arxiv.org/abs/0905.3117v1) | Construct the crossed braiding on the relative center, recover the ordinary center by equivariantization and the neutral center by de-equivariantization. |
| [24](Morita.md#p24) · [Lean](../../papers/P2009_Naidu_Nikshych_Witherspoon_TwistedQuantumDoubles/Main.lean) | Deepak Naidu, Dmitri Nikshych and Sarah Witherspoon, [Fusion subcategories of representation categories of twisted quantum doubles of finite groups](https://arxiv.org/abs/0810.0032v2) | Classify fusion subcategories of twisted doubles and compute inclusions and centralizers. |
| [25](Morita.md#p25) · [Lean](../../papers/P2016_Davydov_Simmons_LagrangianAlgebras/Main.lean) | Alexei Davydov and Darren Simmons, [On Lagrangian algebras in group-theoretical braided fusion categories](https://arxiv.org/abs/1603.04650v1) | Describe connected étale and Lagrangian algebras in twisted pointed centers over ℂ. |
| [26](Morita.md#p26) · [Lean](../../papers/P20211109_Kong_AnyonCondensation/Main.lean) | Liang Kong, [Anyon condensation and tensor categories](https://arxiv.org/abs/1307.8244v7) | Construct the condensed bulk, wall functors and a braided factorization of the wall center. |

## 27–38 · Fusion rules, extensions and categorification

[Proof guide](Fusion.md) · [Client tests](../../Tests/InfluentialFusion.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [27](Fusion.md#p27) · [Lean](../../papers/P2002_Etingof_Nikshych_Ostrik_OnFusionCategories/Main.lean) | Pavel Etingof, Dmitri Nikshych and Viktor Ostrik, [On fusion categories](https://arxiv.org/abs/math/0203060v11) | Prove formal rigidity and finiteness of categorifications and tensor functors up to equivalence. |
| [28](Fusion.md#p28) · [Lean](../../papers/P2006_Gelaki_Nikshych_NilpotentFusionCategories/Main.lean) | Shlomo Gelaki and Dmitri Nikshych, [Nilpotent fusion categories](https://arxiv.org/abs/math/0610726v2) | Construct the universal and square-class gradings and deduce integrality for odd global FP dimension. |
| [29](Fusion.md#p29) · [Lean](../../papers/P2008_Etingof_Nikshych_Ostrik_WeaklyGroupTheoretical/Main.lean) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [Weakly group-theoretical and solvable fusion categories](https://arxiv.org/abs/0809.3031v2) | Detect Morita equivalence by centers. Prove two-prime solvability for weakly group-theoretical inputs. |
| [30](Fusion.md#p30) · [Lean](../../papers/P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy/Main.lean) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, with an appendix by Ehud Meir, [Fusion categories and homotopy theory](https://arxiv.org/abs/0909.3140v2) | Classify marked extensions through invertible components, obstruction classes and torsors. |
| [31](Fusion.md#p31) · [Lean](../../papers/P1998_Tambara_Yamagami_SelfDualFusionRules/Main.lean) | Daisuke Tambara and Shigeru Yamagami, [Tensor Categories with Fusion Rules of Self-Duality for Finite Abelian Groups](https://doi.org/10.1006/jabr.1998.7558) | Recover the bicharacter and scalar from self-duality fusion rules and classify tensor equivalences. |
| [32](Fusion.md#p32) · [Lean](../../papers/P2008_Ostrik_FormalCodegrees/Main.lean) | Victor Ostrik, [On formal codegrees of fusion categories](https://arxiv.org/abs/0810.3242v2) | Prove the d-number property of multifusion formal codegrees, both global dimensions of a fusion category and squared norms of braided simples. |
| [33](Fusion.md#p33) · [Lean](../../papers/P2011_Etingof_Gelaki_ReductionModuloPrimes/Main.lean) | Pavel Etingof and Shlomo Gelaki, [Reductions of tensor categories modulo primes](https://arxiv.org/abs/1102.2517v1) | Specialize a single associator model away from finitely many primes. Prescribed p-adic lifts remain open. |
| [34](Fusion.md#p34) · [Lean](../../papers/P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology/Main.lean) | Azat M. Gainutdinov, Jonas Haferkamp and Christoph Schweigert, [Davydov–Yetter cohomology, comonads and Ocneanu rigidity](https://arxiv.org/abs/1910.06094v2) | Identify Davydov–Yetter cohomology with comonad cohomology, prove multifusion rigidity and compute the bar models for Hopf algebras and their forgetful functors. |
| [35](Fusion.md#p35) · [Lean](../../papers/P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra/Main.lean) | Matthieu Faitg, Azat M. Gainutdinov and Christoph Schweigert, [Davydov–Yetter cohomology and relative homological algebra](https://arxiv.org/abs/2202.12287v4) | Prove the relative Ext comparison and the Yoneda product formula for general finite tensor sources, with dimension formulas and explicit models for Hopf algebras. |
| [36](Fusion.md#p36) · [Lean](../../papers/P2019_Liu_Palcoux_Wu_FusionBialgebras/Main.lean) | Zhengwei Liu, Sébastien Palcoux and Jinsong Wu, [Fusion bialgebras and Fourier analysis](https://arxiv.org/abs/1910.12059v5) | Construct fusion bialgebras, prove Fourier and uncertainty bounds, and derive the dual Schur obstruction for every unitary fusion category. Track the effect of the weights on equality and shifts. |
| [37](Fusion.md#p37) · [Lean](../../papers/P20210226_Etingof_Nikshych_Ostrik_UnitaryCategorification/Main.lean) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [On a necessary condition for unitary categorification of fusion rings](https://arxiv.org/abs/2102.13239v2) | Prove the unitary matrix inequalities, spherical tensor formulas and Isaacs criteria, including the finite-group and modular cases. |
| [38](Fusion.md#p38) · [Lean](../../papers/P1997_Davydov_TwistingMonoidalStructures/Main.lean) | A. A. Davydov, [Twisting of monoidal structures](https://arxiv.org/abs/q-alg/9703001v1) | Evaluate at a generator, recover twisting classes from all tensor powers, check gauge preservation, compute base change in every degree for commutative finite projective coefficients, compute the tangent fibre and its obstruction to linearity, identify the bimodule complex with centres and Amitsur cohomology in the commutative case, and recover the bar complex before and after twisting, regular Galois coalgebras and outer automorphism kernel for bialgebra modules. |

## 39–50 · Coherence, reconstruction and semisimplification

[Proof guide](Foundations.md) · [Client tests](../../Tests/InfluentialFoundations.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [39](Foundations.md#p39) · [Lean](../../papers/P1963_MacLane_NaturalAssociativity/Main.lean) | Saunders Mac Lane, [Natural associativity and commutativity](https://www.mscs.dal.ca/~selinger/papers/papers/graphical-bib/public/MacLane-natural-associativity-and-commutativity-1963.pdf#page=6) | Characterize coherence of iterated tensor functors by the pentagon, symmetry, hexagon and unit diagrams in the three settings of §§3–5. Realize each permutation and detect universal equality on tuples of values. |
| [40](Foundations.md#p40) · [Lean](../../papers/P2006_Kock_UnitsInMonoidalCategories/Main.lean) | Joachim Kock, [Elementary remarks on units in monoidal categories](https://arxiv.org/abs/math/0507349) | Compare unit structures before choosing a unit. Prove the isomorphisms of categories of units, of strict 2-categories of strong monoidal functors and of categories of monoid objects. Characterize lax compatibility and separate the two unit laws. |
| [41](Foundations.md#p41) · [Lean](../../papers/P1993_Joyal_Street_BraidedTensorCategories/Main.lean) | André Joyal and Ross Street, [Braided tensor categories](https://doi.org/10.1016/aima.1993.1055) | Characterize universal diagram equality by Artin braid equality. Construct the free braided monoidal category on one object and on a set of colours, with the equivalences on functors and transformations. The reader also includes braided strictification and the pointed fusion case. |
| [42](Foundations.md#p42) · [Lean](../../papers/P2004_Baez_Lauda_TwoGroups/Main.lean) | John C. Baez and Aaron D. Lauda, [Higher-Dimensional Algebra V. 2-Groups](https://arxiv.org/abs/math/0307200) | Classify categorical groups up to equivalence by their groups, modules and third cohomology classes. |
| [43](Foundations.md#p43) · [Lean](../../papers/P1960_Watts_AdditiveFunctors/Main.lean) | Charles E. Watts, [Intrinsic characterizations of some additive functors](https://doi.org/10.1090/S0002-9939-1960-0118757-0) | Prove the tensor and both Hom criteria for arbitrary rings, identify their scalar actions and extend the three comparisons to equivalences of categories. |
| [44](Foundations.md#p44) · [Lean](../../papers/P1990_Deligne_CategoriesTannakiennes/Main.lean) | Pierre Deligne, [Catégories tannakiennes](https://www.math.columbia.edu/~dejong/tannakian/Deligne-Categories-tannakiennes.pdf#page=55) | Equate the fiber functor, natural dimension and exterior-power criteria in the complex symmetric fusion case. |
| [45](Foundations.md#p45) · [Lean](../../papers/P2003_Etingof_Ostrik_FiniteTensorCategories/Main.lean) | Pavel Etingof and Victor Ostrik, [Finite tensor categories](https://arxiv.org/abs/math/0301027v2) | Preserve projectives under dominant quasi-tensor functors and compute the image of the regular object. |
| [46](Foundations.md#p46) · [Lean](../../papers/P2004_Etingof_Nikshych_Ostrik_RadfordFormula/Main.lean) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [An analogue of Radford’s S⁴-formula for finite tensor categories](https://arxiv.org/abs/math/0404504v1) | Compare double duals over any field and deduce finite order, transparency and factorizable unimodularity. |
| [47](Foundations.md#p47) · [Lean](../../papers/P1985_Radford_HopfAlgebrasWithProjection/Main.lean) | David E. Radford, [The structure of Hopf algebras with a projection](https://doi.org/10.1016/0021-8693(85)90124-3) | Recover a split Hopf projection from its braided coinvariants by bosonization. |
| [48](Foundations.md#p48) · [Lean](../../papers/P1998_Barrett_Westbury_SphericalCategories/Main.lean) | John W. Barrett and Bruce W. Westbury, [Spherical categories](https://arxiv.org/abs/hep-th/9310164v2) | Construct the spherical quotient by negligible morphisms and prove nondegeneracy of its trace over a field. |
| [49](Foundations.md#p49) · [Lean](../../papers/P2019_Etingof_Ostrik_Semisimplification/Main.lean) | Pavel Etingof and Victor Ostrik, [On semisimplification of tensor categories](https://arxiv.org/abs/1801.04409v4) | Construct the Karoubian semisimplification and prove compatibility with equivariantization and dimension-scaling adjoints. |
| [50](Foundations.md#p50) · [Lean](../../papers/P20241206_Galindo_UnitaryFusionCategories/Main.lean) | César Galindo, [On braided and ribbon unitary fusion categories](https://arxiv.org/abs/1209.2022v3) | Prove automatic unitarity of every braiding and existence and uniqueness of the unitary ribbon for the given dagger. |

## 51–57 · Classification and dimension

[Proof guide](Classification.md) · [Client tests](../../Tests/InfluentialClassification.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [51](Classification.md#p51) · [Lean](../../papers/P2002_Ostrik_FusionCategoriesRank2/Main.lean) | Viktor Ostrik, [Fusion categories of rank 2](https://arxiv.org/abs/math/0203255v1) | The nonunit generator squares to 1 or 1 + X. Both rings have tensor realizations. |
| [52](Classification.md#p52) · [Lean](../../papers/P2013_Ostrik_PivotalFusionCategoriesRank3/Main.lean) | Victor Ostrik, [Pivotal fusion categories of rank 3](https://arxiv.org/abs/1309.4822v1) | Every complex rank-three fusion category admits a spherical structure and realizes one of five based rings. |
| [53](Classification.md#p53) · [Lean](../../papers/P2014_Larson_NonSelfDualRank4/Main.lean) | Hannah K. Larson, [Pseudo-unitary non-self-dual fusion categories of rank 4](https://arxiv.org/abs/1401.1879v2) | One nontrivial dual pair leaves six possible rank-four multiplication tables, even without pseudo-unitarity. |
| [54](Classification.md#p54) · [Lean](../../papers/P2002_Siehler_NearGroupCategories/Main.lean) | Jacob Siehler, [Near-group categories](https://arxiv.org/abs/math/0209073) | Derive the near-group fusion rule and prove the positive-multiplicity order bound for C₃. |
| [55](Classification.md#p55) · [Lean](../../papers/P2003_Etingof_Gelaki_Ostrik_DimensionPQ/Main.lean) | Pavel Etingof, Shlomo Gelaki and Viktor Ostrik, [Classification of fusion categories of dimension pq](https://arxiv.org/abs/math/0304194) | For p < q, a nonintegral simple forces p = 2, a pointed neutral component and just one simple of dimension √q outside it. |
| [56](Classification.md#p56) · [Lean](../../papers/P2018_Ostrik_GlobalDimensions/Main.lean) | Victor Ostrik, [Remarks on global dimensions of fusion categories](https://arxiv.org/abs/1804.08761) | At fixed intrinsic dimension, families admitting pseudo-unitary conjugates have finitely many tensor-equivalence classes. |
| [57](Classification.md#p57) · [Lean](../../papers/P2007_Rowell_Stong_Wang_ClassificationOfModularCategories/Main.lean) | Eric Rowell, Richard Stong and Zhenghan Wang, [On classification of modular tensor categories](https://arxiv.org/abs/0712.1377v4) | Determine the rank-two Hopf-link matrix, including both possible equations for the nonunit dimension. |

## 58–64 · Symmetry and gauging

[Proof guide](Symmetry.md) · [Client tests](../../Tests/InfluentialSymmetry.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [58](Symmetry.md#p58) · [Lean](../../papers/P2006_Ostrik_DrinfeldDoubleModules/Main.lean) | Viktor Ostrik, [Module categories over the Drinfeld double of a finite group](https://arxiv.org/abs/math/0202130v2) | Present indecomposable semisimple module categories over twisted graded spaces by a subgroup and cochain. |
| [59](Symmetry.md#p59) · [Lean](../../papers/P2005_Willerton_TwistedDrinfeldDouble/Main.lean) | Simon Willerton, [The twisted Drinfeld double of a finite group via gerbes and finite groupoids](https://arxiv.org/abs/math/0503266v1) | Use projective representations of centralizers to classify the simple modules of a twisted double. |
| [60](Symmetry.md#p60) · [Lean](../../papers/P2000_Coste_Gannon_Ruelle_FiniteGroupModularData/Main.lean) | Antoine Coste, Terry Gannon and Philippe Ruelle, [Finite Group Modular Data](https://arxiv.org/abs/hep-th/0001158v2) | Compute the Hopf matrix, twists and fusion coefficients from commuting fluxes and projective characters. |
| [61](Symmetry.md#p61) · [Lean](../../papers/P2019_Burciu_Natale_FusionRulesOfEquivariantizations/Main.lean) | Sebastian Burciu and Sonia Natale, [Fusion rules of equivariantizations of fusion categories](https://arxiv.org/abs/1206.6625v2) | Split tensor products by double cosets and compute their multiplicities by projective intertwiners on triple stabilizers. |
| [62](Symmetry.md#p62) · [Lean](../../papers/P2004_Muger_GaloisExtensions/Main.lean) | Michael Müger, [Galois extensions of braided tensor categories and braided crossed G-categories](https://arxiv.org/abs/math/0209093v2) | Recover a braided fusion category from the crossed braiding obtained by de-equivariantizing along Rep(G). |
| [63](Symmetry.md#p63) · [Lean](../../papers/P2004_Kirillov_EquivariantModularCategories/Main.lean) | Alexander Kirillov Jr., [On G-equivariant modular categories](https://arxiv.org/abs/math/0401119v1) | Construct the gauged braiding and test modularity for supplied ribbons using faithfulness and neutral modularity. |
| [64](Symmetry.md#p64) · [Lean](../../papers/P2016_CuiEtAl_GaugingSymmetry/Main.lean) | Shawn X. Cui, César Galindo, Julia Yael Plavnik and Zhenghan Wang, [On Gauging Symmetry of Modular Categories](https://arxiv.org/abs/1510.03475v3) | Gauging a faithful extension multiplies global FP dimension by the square of the group order and preserves and reflects weak integrality. |

## 65–70 · Topology and modular functors

[Proof guide](Topology.md) · [Client tests](../../Tests/InfluentialTopology.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [65](Topology.md#p65) · [Lean](../../papers/P1989_Moore_Seiberg_ClassicalAndQuantumCFT/Main.lean) | Gregory Moore and Nathan Seiberg, [Classical and quantum conformal field theory](https://doi.org/10.1007/BF01238857) | Reconstruct braidings from multiplicity-free consistency equations on graded vector spaces. |
| [66](Topology.md#p66) · [Lean](../../papers/P1994_Beauville_ConformalBlocks/Main.lean) | Arnaud Beauville, [Conformal blocks, fusion rules and the Verlinde formula](https://arxiv.org/abs/alg-geom/9405001v1) | Compute categorical block dimensions for every genus and ordered list of boundary labels using the spectrum of handle insertion. |
| [67](Topology.md#p67) · [Lean](../../papers/P1994_Lyubashenko_MappingClassGroups/Main.lean) | Volodymyr Lyubashenko, [Invariants of 3-manifolds and projective representations of mapping class groups via quantum groups at roots of unity](https://arxiv.org/abs/hep-th/9405167v2) | Obtain the projective SL(2,ℤ) action on the closed torus from the Hopf matrix and inverse twists. |
| [68](Topology.md#p68) · [Lean](../../papers/P2000_Bantay_VerlindeGeneralizations/Main.lean) | Peter Bantay, [On generalizations of Verlinde's formula](https://arxiv.org/abs/hep-th/0007164v1) | Compute the torus involution trace as a four-point twisted dimension and a sum of squared indicators. |
| [69](Topology.md#p69) · [Lean](../../papers/P2018_Ng_Schopieray_Wang_HigherGaussSums/Main.lean) | Siu-Hung Ng, Andrew Schopieray and Yilong Wang, [Higher Gauss sums of modular categories](https://arxiv.org/abs/1812.11234v2) | Prove Galois identities in signed degrees, compute higher phases for centers and local modules, and prove Witt invariance at coprime indices. |
| [70](Topology.md#p70) · [Lean](../../papers/P1991_Reshetikhin_Turaev_ThreeManifoldInvariants/Main.lean) | N. Reshetikhin and V. G. Turaev, [Invariants of 3-manifolds via link polynomials and quantum groups](https://doi.org/10.1007/BF01239527) | Show that the surgery normalization cancels the factors for either sign of a framed unknot insertion. |

## 71–80 · Reconstruction and Hopf algebras

[Proof guide](Reconstruction.md) · [Client tests](../../Tests/InfluentialReconstruction.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [71](Reconstruction.md#p71) · [Lean](../../papers/P1977_Takeuchi_ComoduleMoritaTheorems/Main.lean) | Mitsuhiro Takeuchi, [Morita theorems for categories of comodules](https://zbmath.org/0385.18007) | Present locally finite abelian categories by finite comodules over any field and prove uniqueness for the prescribed simple dimensions. |
| [72](Reconstruction.md#p72) · [Lean](../../papers/P2012_LopezFranco_TensorProducts/Main.lean) | Ignacio López Franco, [Tensor products of finitely cocomplete and abelian categories](https://arxiv.org/abs/1212.1545) | Construct the Deligne product of locally finite abelian categories over any field, including nonsplit categories. |
| [73](Reconstruction.md#p73) · [Lean](../../papers/P2008_Day_Pastro_FrobeniusMonoidalFunctors/Main.lean) | Brian Day and Craig Pastro, [Note on Frobenius monoidal functors](https://arxiv.org/abs/0801.4107v2) | Frobenius monoidal functors preserve dual pairs. Transformations respecting both structures are invertible at dualizable objects. |
| [74](Reconstruction.md#p74) · [Lean](../../papers/P2011_McCurdy_GraphicalTannakaDuality/Main.lean) | Micah Blake McCurdy, [Graphical Methods for Tannaka Duality of Weak Bialgebras and Weak Hopf Algebras in Arbitrary Braided Monoidal Categories](https://arxiv.org/abs/1110.5542) | Reconstruct a weak bialgebra from a separable Frobenius functor to vector spaces and a weak antipode from duality. |
| [75](Reconstruction.md#p75) · [Lean](../../papers/P1992_Majid_QuasiHopfTannakaKrein/Main.lean) | Shahn Majid, [Tannaka–Krein theorem for quasi-Hopf algebras and other results](https://doi.org/10.1090/conm/134/1187289) | Reconstruct a finite quasi-Hopf algebra from a rigid finite category and its quasi-fiber functor. |
| [76](Reconstruction.md#p76) · [Lean](../../papers/P1987_Drinfeld_QuantumGroups/Main.lean) | Vladimir G. Drinfeld, [Quantum groups](https://maths-people.anu.edu.au/~nwhite/crystals/drinfeldICM.pdf#page=19) | Construct the quantum double by cross relations, compute its universal R-matrix and compare its modules with the center. |
| [77](Reconstruction.md#p77) · [Lean](../../papers/P1989_Drinfeld_QuasiHopfAlgebras/Main.lean) | Vladimir G. Drinfeld, [Quasi-Hopf algebras](https://www.mathnet.ru/eng/aa53) | Construct tensor products and duals of modules and the equivalence induced by a change of gauge. |
| [78](Reconstruction.md#p78) · [Lean](../../papers/P2002_Schauenburg_FiniteQuasiHopfAlgebras/Main.lean) | Peter Schauenburg, [Two characterizations of finite quasi-Hopf algebras](https://arxiv.org/abs/math/0207069) | Recover a quasi-antipode on a finite quasi-bialgebra from right rigidity of its finite modules. |
| [79](Reconstruction.md#p79) · [Lean](../../papers/P1989_Nichols_Zoeller_HopfAlgebraFreeness/Main.lean) | W. D. Nichols and M. B. Zoeller, [A Hopf algebra freeness theorem](https://doi.org/10.2307/2374514) | Prove freeness for arbitrary relative left Hopf modules and construct left and right bases of the ambient Hopf algebra over any field. |
| [80](Reconstruction.md#p80) · [Lean](../../papers/P1988_Larson_Radford_CosemisimpleHopfAlgebras/Main.lean) | Richard G. Larson and David E. Radford, [Finite-dimensional cosemisimple Hopf algebras in characteristic 0 are semisimple](https://doi.org/10.1016/0021-8693(88)90107-X) | In characteristic zero, relate cosemisimplicity to involutivity and semisimplicity of finite-dimensional representations. |

## 81–90 · Bicategories and fusion 2-categories

[Proof guide](Higher.md) · [Client tests](../../Tests/InfluentialHigher.lean) · [Dependency audit](../../CatLib/TwoCategory/README.md)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [81](Higher.md#p81) · [Lean](../../papers/P1967_Benabou_IntroductionToBicategories/Main.lean) | Jean Bénabou, [Introduction to bicategories](https://doi.org/10.1007/BFb0074299) | Turn a monoidal category into a one-object bicategory and identify adjoints with duals. |
| [82](Higher.md#p82) · [Lean](../../papers/P1974_Kelly_Street_ElementsOf2Categories/Main.lean) | G. M. Kelly and Ross Street, [Review of the elements of 2-categories](https://doi.org/10.1007/BFb0063101) | Paste mates horizontally and vertically, and transfer linear combinations across adjunctions. |
| [83](Higher.md#p83) · [Lean](../../papers/P1998_Leinster_BasicBicategories/Main.lean) | Tom Leinster, [Basic Bicategories](https://arxiv.org/abs/math/9810017) | Prove bicategorical Yoneda and strictify by the image of the representables. |
| [84](Higher.md#p84) · [Lean](../../papers/P2004_Elgueta_Coordinatized2Vect/Main.lean) | Josep Elgueta, [A strict totally coordinatized version of Kapranov and Voevodsky’s 2-category 2Vect](https://arxiv.org/abs/math/0406475) | Compute hom categories by matrices and decompose a 2-vector space into copies of Vect. |
| [85](Higher.md#p85) · [Lean](../../papers/P2014_Chen_SeparableFunctorsAndMonads/Main.lean) | Xiao-Wu Chen, [A note on separable functors and monads](https://arxiv.org/abs/1403.1332) | Characterize separable right adjoints, prove derived comparison for exact separable monads, and compare equivariance before and after bounded derivation. |
| [86](Higher.md#p86) · [Lean](../../papers/P2019_Gaiotto_JohnsonFreyd_Condensations/Main.lean) | Davide Gaiotto and Theo Johnson-Freyd, [Condensations in higher categories](https://arxiv.org/abs/1905.09566) | Compose 2-condensations and split their induced nonunital monads. |
| [87](Higher.md#p87) · [Lean](../../papers/P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/Main.lean) | Christopher L. Douglas and David J. Reutter, [Fusion 2-categories and a state-sum invariant for 4-manifolds](https://arxiv.org/abs/1812.11933) | Reconstruct a finite semisimple 2-category as modules and prove braided fusion of loops at the unit. Continue with the [state sum](StateSum.md#p111). |
| [88](Higher.md#p88) · [Lean](../../papers/P20201231_Decoppet_MultifusionCategories/Main.lean) | Thibault D. Décoppet, [Multifusion Categories and Finite Semisimple 2-Categories](https://arxiv.org/abs/2012.15774) | Construct a generator and prove the comparison at any generator is locally an equivalence. |
| [89](Higher.md#p89) · [Lean](../../papers/P2006_Joyal_Kock_WeakUnits/Main.lean) | André Joyal and Joachim Kock, [Weak units and homotopy 3-types](https://arxiv.org/abs/math/0602084) | Construct the braiding on unit endomorphisms from interchange and unit comparisons. |
| [90](Higher.md#p90) · [Lean](../../papers/P2007_Cheng_Gurski_DegenerateTricategories/Main.lean) | Eugenia Cheng and Nick Gurski, [The periodic table of n-categories for low dimensions II. Degenerate tricategories](https://arxiv.org/abs/0706.2307) | Deloop a braided category and recover its original braiding. |

## 91–93 · Algebras and higher Morita theory

[Proof guide](HigherAlgebra.md) · [Client tests](../../Tests/InfluentialHigherAlgebra.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [91](HigherAlgebra.md#p91) · [Lean](../../papers/P20210723_Decoppet_SemisimpleModule2Categories/Main.lean) | Thibault D. Décoppet, [Finite Semisimple Module 2-Categories](https://arxiv.org/abs/2107.11037) | Construct external actions and reconstruct a reflective ordered module from the internal end of its generator. |
| [92](HigherAlgebra.md#p92) · [Lean](../../papers/P20220513_Decoppet_RigidAndSeparableAlgebras/Main.lean) | Thibault D. Décoppet, [Rigid and Separable Algebras in Fusion 2-Categories](https://arxiv.org/abs/2205.06453) | Identify algebras in 2Vect with linear monoidal presentations and split multiplication for multifusion input in characteristic zero. |
| [93](HigherAlgebra.md#p93) · [Lean](../../papers/P20220818_Decoppet_MoritaTheoryOfFusion2Categories/Main.lean) | Thibault D. Décoppet, [The Morita Theory of Fusion 2-Categories](https://arxiv.org/abs/2208.08722) | Identify modifications with bimodule transformations and prove Morita biequivalence for reflective ordered modules. |

## 94–98 · Higher centers and braidings

[Proof guide](HigherCenters.md) · [Client tests](../../Tests/InfluentialHigherCenters.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [94](HigherCenters.md#p94) · [Lean](../../papers/P1995_Baez_Neuchl_BraidedMonoidal2Categories/Main.lean) | John C. Baez and Martin Neuchl, [Higher-Dimensional Algebra I: Braided Monoidal 2-Categories](https://arxiv.org/abs/q-alg/9511013) | Lift a Gray braiding to half-braidings and classify normalized scalar center objects and their hom categories. |
| [95](HigherCenters.md#p95) · [Lean](../../papers/P2011_Gurski_LoopSpacesAndCoherence/Main.lean) | Nick Gurski, [Loop spaces, and coherence for monoidal and braided monoidal bicategories](https://arxiv.org/abs/1102.0981) | Compare Yang–Baxter pastings and prove uniqueness of the inverse modification compatible with chosen cancellations. |
| [96](HigherCenters.md#p96) · [Lean](../../papers/P2011_Schappi_FormalTannakaDuality/Main.lean) | Daniel Schäppi, [The formal theory of Tannaka duality](https://arxiv.org/abs/1112.5213) | Relate symmetry to the adjoint triangle and construct coherent contractions from a syllepsis. |
| [97](HigherCenters.md#p97) · [Lean](../../papers/P20221109_Decoppet_DrinfeldCenters/Main.lean) | Thibault D. Décoppet, [Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories](https://arxiv.org/abs/2211.04917) | Recover the scalar center from bimodule endofunctors and transport braided centers by bitorsors and ordered Morita equivalences. See also [connectedness and Witt equivalence](Structural.md#p106). |
| [98](HigherCenters.md#p98) · [Lean](../../papers/P20210531_JohnsonFreyd_Reutter_MinimalNondegenerateExtensions/Main.lean) | Theo Johnson-Freyd and David Reutter, [Minimal nondegenerate extensions](https://arxiv.org/abs/2105.15167) | Construct minimal nondegenerate extensions over ℂ, prove surjectivity onto the super-Witt group and identify the framed pairing in pointed centers. |

## 99–100 · Higher anyon condensation

[Proof guide](HigherCondensation.md) · [Client tests](../../Tests/InfluentialHigherCondensation.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [99](HigherCondensation.md#p99) · [Lean](../../papers/P20200614_Davydov_Nikshych_BraidedPicardGroups/Main.lean) | Alexei Davydov and Dmitri Nikshych, [Braided Picard groups and graded extensions of braided tensor categories](https://arxiv.org/abs/2006.08022) | Construct braided module categories and identify regular local endomorphisms with the Müger center. |
| [100](HigherCondensation.md#p100) · [Lean](../../papers/P20230706_Decoppet_Xu_LocalModules/Main.lean) | Thibault D. Décoppet and Hao Xu, [Local Modules in Braided Monoidal 2-Categories](https://arxiv.org/abs/2307.02843) | Construct the Gray local 2-category and prove that, for braided fusion input, connectedness and Müger nondegeneracy characterize an underlying biequivalence with 2Vect. |

## 101–104 · Pointed fusion 2-categories

[Proof guide](PointedHigher.md) · [Client tests](../../Tests/InfluentialPointedHigher.lean)

| No. | Paper | Construction or theorem |
| --- | --- | --- |
| [101](PointedHigher.md#p101) · [Lean](../../papers/P20201015_JohnsonFreyd_Yu_GrouplikeFusion2Categories/Main.lean) | Theo Johnson-Freyd and Matthew Yu, [Fusion 2-categories with no line operators are grouplike](https://arxiv.org/abs/2010.07950) | Compute the simple graded objects, their linear loop categories and both convolution inverses. |
| [102](PointedHigher.md#p102) · [Lean](../../papers/P2004_Elgueta_RepresentationsOf2Groups/Main.lean) | Josep Elgueta, [Representation theory of 2-groups on finite dimensional 2-vector spaces](https://arxiv.org/abs/math/0408120) | Compare module categories with weak actions on homogeneous lines, intertwiners and modifications. |
| [103](PointedHigher.md#p103) · [Lean](../../papers/P2019_Kong_Tian_Zhou_DijkgraafWittenCenter/Main.lean) | Liang Kong, Yin Tian and Shan Zhou, [The center of monoidal 2-categories in 3+1D Dijkgraaf-Witten Theory](https://arxiv.org/abs/1905.04644) | Transgress the pentagonator, construct centralizer blocks and decide the Klein stabilizer test. |
| [104](PointedHigher.md#p104) · [Lean](../../papers/P20230613_Decoppet_Yu_Fiber2Functors/Main.lean) | Thibault D. Décoppet and Matthew Yu, [Fiber 2-Functors and Tambara-Yamagami Fusion 2-Categories](https://arxiv.org/abs/2306.08117) | Classify the scalar skeleton and lift subgroup data to simple sectors, walls and reduced Lagrangian algebras. |

## 105–108 · Structural theory of fusion 2-categories

[Proof guide](Structural.md) · [Client tests](../../Tests/InfluentialStructural.lean)

| No. | Paper | Construction or theorem |
| --- | --- | --- |
| [105](Structural.md#p105) · [Lean](../../papers/P20231128_Decoppet_DualizabilityOfFusion2Categories/Main.lean) | Thibault D. Décoppet, [On the Dualizability of Fusion 2-Categories](https://arxiv.org/abs/2311.16827) | Recognize equivalent condensates via separable loop algebras and compute the Douglas–Reutter dimension componentwise. |
| [106](Structural.md#p106) · [Lean](../../papers/P20241219_Decoppet_Sanford_MoritaConnectedness/Main.lean) | Thibault D. Décoppet and Sean Sanford, [Compact Semisimple Tensor 2-Categories are Morita Connected](https://arxiv.org/abs/2412.15019) | Reconstruct the unit component, prove a support criterion for connectedness and trivialize scalar twists on finite covers. |
| [107](Structural.md#p107) · [Lean](../../papers/P20240305_Decoppet_FermionicExtensions/Main.lean) | Thibault Didier Décoppet, [Extension Theory and Fermionic Strongly Fusion 2-Categories](https://arxiv.org/abs/2403.03211) | Classify scalar extensions of a fixed group sequence and compute the obstruction for a split extension of order 32. |
| [108](Structural.md#p108) · [Lean](../../papers/P20241108_DecoppetEtAl_ClassificationOfFusion2Categories/Main.lean) | Thibault D. Décoppet, Peter Huston, Theo Johnson-Freyd, Dmitri Nikshych, David Penneys, Julia Plavnik, David Reutter and Matthew Yu, [The Classification of Fusion 2-Categories](https://arxiv.org/abs/2411.05907) | Prove bounded-rank finiteness and formal rigidity of scalar pointed models and specialize their symmetry groups. |

## 109–113 · Four-dimensional state sums

[Proof guide](StateSum.md) · [Client tests](../../Tests/InfluentialStateSum.lean)

| No. | Paper | Result in Lean |
| --- | --- | --- |
| [109](StateSum.md#p109) · [Lean](../../papers/P2012_Barrett_Meusburger_Schaumann_GrayCategoriesWithDuals/Main.lean) | John W. Barrett, Catherine Meusburger and Gregor Schaumann, [Gray categories with duals and their diagrams](https://arxiv.org/abs/1211.0529) | Prove cyclicity, perfect trace pairings and tests for agreement of four diagram closures. |
| [110](StateSum.md#p110) · [Lean](../../papers/P20210525_ChenEtAl_QSystemCompletion/Main.lean) | Quan Chen, Roberto Hernández Palomares, Corey Jones and David Penneys, [Q-system completion for C* 2-categories](https://arxiv.org/abs/2105.12010) | Construct unitary braided loop categories and prove norm estimates for composing and reflecting 2-cells. |
| [111](StateSum.md#p111) · [Lean](../../papers/P1998_Mackaay_Spherical2Categories/Main.lean) | Marco Mackaay, [Spherical 2-categories and 4-manifold invariants](https://arxiv.org/abs/math/9805030) | Construct the two 10j tensors, trace-dual contraction and normalized sum on fixed incidence data using Douglas–Reutter’s formulation. |
| [112](StateSum.md#p112) · [Lean](../../papers/P2014_Wan_Wang_He_TwistedGaugeTheory/Main.lean) | Yidun Wan, Juven Wang and Huan He, [Twisted Gauge Theory Model of Topological Phases in Three Dimensions](https://arxiv.org/abs/1409.3216) | Prove the pointed Pachner identities, descent to fourth cohomology and a boundary gauge projector. |
| [113](StateSum.md#p113) · [Lean](../../papers/P2018_WangEtAl_GappedBoundaryTheory/Main.lean) | Hongyu Wang, Yingcheng Li, Yuting Hu and Yidun Wan, [Gapped Boundary Theory of the Twisted Gauge Theory Model of Three-Dimensional Topological Orders](https://arxiv.org/abs/1807.11083) | Prove subgroup and folded interface cancellation, transfer matrix composition and boundary reflection positivity. |

## Checking the proofs

```powershell
lake build papers
foreach ($name in 'InfluentialModular','InfluentialMorita','InfluentialFusion','InfluentialFoundations',
    'InfluentialClassification','InfluentialSymmetry','InfluentialTopology','InfluentialReconstruction',
    'InfluentialHigher','InfluentialHigherAlgebra','InfluentialHigherCenters',
    'InfluentialHigherCondensation','InfluentialPointedHigher','InfluentialStructural',
    'InfluentialStateSum','TraceQuotient','HigherPivotal','HigherUnitary','HigherTenJ','HigherTriangulation',
    'StabilizerReciprocity','BantayHalfTwist','DerivedComparison',
    'EquivariantTriangles','BoundedComparison','EquivariantFusion','MultifusionCodegrees',
    'KaroubianSemisimplification','SemisimplificationFunctors',
    'UnitStructures','UnitFunctors','MacLaneCoherence','BraidedCoherence','RelativeCenter','SphericalMoments',
    'FourierWeights','FourierUncertainty','FourierConvolution','QuantumSchur','Schauenburg','BimoduleCenter',
    'ComonadResolutions','HochschildComparison','CentralCochains','DinaturalCochains','DoubleBar',
    'HochschildFiber','RelativeResolutions','RelativeExtensions','RelativeTensorExt',
    'ExteriorExt','SmashProductExt','RelativeDavydovYetter','DavydovYetterProducts',
    'DavydovYetterAction','HopfCochains','HopfExtensions','DiagonalExt',
    'PrincipalExt',
    'GeneratorEvaluation','CofreeEvaluation',
    'TensoratorTwists','TwistKernel','AssociatorTwists',
    'TensorNerve','CosimplicialOrbits','GaugeObstruction',
    'TensorNerveTwists','TangentCohomology','TangentAlgebra','TensorPowerProducts',
    'ModuleObjectAdjunctions','DavydovBaseChange','BaseChangeObstructions',
    'BalancedModules','TensorPowerDensity','PowerBaseChange','PowerDeformations',
    'BialgebraModules','BarEvaluation','BarFaces','BarGrouplikes',
    'TwistNormalization','TwistedCoproduct','RegularGalois','GaloisGenerator',
    'BialgebraOuter','TwistOuterKernel',
    'PrimitiveCups','FullTangentObstruction',
    'TwistedBar','TwistGauges',
    'BimoduleProjectiveGenerator','BimodulePowerAlgebras','BimoduleSimplicialMaps','BimoduleAmitsur',
    'WattsTensor','WattsHom','WattsEquivalences',
    'RadfordComparison') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```

The readers expose original declarations with `#check`. The tests apply them to new inputs and inspect dependencies with `#print axioms`. The [trace quotient test](../../Tests/TraceQuotient.lean) also exercises the linear construction independently of monoidal structure. The fifteen reader tests contain 1,395 axiom checks, including 209 in the state-sum client. The trace quotient test adds eight. The [pivotal](../../Tests/HigherPivotal.lean), [unitary](../../Tests/HigherUnitary.lean), [10j](../../Tests/HigherTenJ.lean) and [simplicial](../../Tests/HigherTriangulation.lean) clients add 45, 61, 43 and 21 checks. The [stabilizer](../../Tests/StabilizerReciprocity.lean), [half-turn](../../Tests/BantayHalfTwist.lean) and [derived comparison](../../Tests/DerivedComparison.lean) clients add 15, 8 and 11 checks. The [equivariant triangle](../../Tests/EquivariantTriangles.lean) and [bounded comparison](../../Tests/BoundedComparison.lean) clients add 9 and 20 checks. The [equivariant fusion](../../Tests/EquivariantFusion.lean) client adds 31 checks. The [multifusion codegree](../../Tests/MultifusionCodegrees.lean) client adds 34. The [Karoubian semisimplification](../../Tests/KaroubianSemisimplification.lean) and [functor compatibility](../../Tests/SemisimplificationFunctors.lean) clients add 36 and 60. The [unit structures](../../Tests/UnitStructures.lean) and [unit functors](../../Tests/UnitFunctors.lean) clients add 36 and 27. The [Mac Lane coherence](../../Tests/MacLaneCoherence.lean) client adds 39 and the [braided coherence](../../Tests/BraidedCoherence.lean) client adds 47. The [graded center](../../Tests/RelativeCenter.lean) client checks 70 declarations. The [matrix and spherical moments](../../Tests/SphericalMoments.lean) client checks 71. The [Fourier weights](../../Tests/FourierWeights.lean), [uncertainty](../../Tests/FourierUncertainty.lean), [convolution](../../Tests/FourierConvolution.lean) and [quantum Schur](../../Tests/QuantumSchur.lean) clients add 46, 44, 84 and 55 checks. The [Schauenburg](../../Tests/Schauenburg.lean) client checks 33 declarations and [BimoduleCenter](../../Tests/BimoduleCenter.lean) checks 37. The [Radford comparison](../../Tests/RadfordComparison.lean) client checks 15. The clients linked under [34](Fusion.md#p34) and [35](Fusion.md#p35) check the comonad, relative Ext and Hopf algebra comparisons. Together the clients contain 4,068 checks. The permitted standard Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. Counts include repeated checks in independent clients.

The guides follow the [contribution guide](../../CONTRIBUTION.md) and [implementation principles](../../principles.md). When an existing result suffices, the reader points to it directly. For new proofs, import the linked subject module under `CatLib` to use it without loading an entire reader. Examples include [factorization and transparent objects](../../CatLib/TensorCategory/Center/TransparentObjects.lean), [descent of half-braidings](../../CatLib/FusionCategory/Center/LocalDescent.lean), [specialization away from finitely many primes](../../CatLib/FusionCategory/GoodReduction/Existence.lean) and [semisimplification](../../CatLib/TensorCategory/Pivotal/Semisimplification.lean).
