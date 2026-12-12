# Fifty papers on fusion categories, modularity and categorical constructions

[Lean proof inventory](Proofs.md) · [All four readers](../Influential.lean) · [How to check the proofs](#checking-the-proofs) · [Research areas in CatLib](../../README.md#browse-definitions-and-theorems)

The selection follows three problems in CatLib. Which fusion rules can be realized? How much of a modular category can be recovered from its invariants? How do centers, extensions and condensation change a category? I prioritized results that support several later arguments, supply a general construction or give an obstruction usable in classification. The numbers give a thematic reading order. Influence is a judgment about these research problems, without a citation-count ranking.

**How to read the list.** Follow a paper title to the source and its number to the statement, hypotheses, proof files and limits of coverage. The last column names the result one can use in Lean. Each entry has at least one checked theorem or construction. The [proof inventory](Proofs.md) distinguishes new declarations from earlier results. Some are categorical forms of results from conformal field theory. Others cover a special case or one implication. Neither the presence of a paper nor a successful axiom audit implies that all its main theorems have been formalized.

## Where to start

| Research question | Suggested route |
| --- | --- |
| Can a multiplication table come from a modular category? | [Verlinde inversion](Modular.md#p01) → [codegrees](Fusion.md#p32) → [Schur tests](Fusion.md#p36) → [rank-finiteness](Modular.md#p13) |
| How can I recognize the same category in different presentations? | [Module categories](Morita.md#p14) → [Morita equivalence and centers](Fusion.md#p29) → [pointed centers](Morita.md#p22) → [twisted doubles](Morita.md#p24) |
| What determines the modular representation? | [Indicators and exponents](Modular.md#p09) → [congruence level](Modular.md#p10) → [Galois action](Modular.md#p12) |
| How do I build new examples? | [Graded extensions](Fusion.md#p30), [local modules](Morita.md#p19), [condensation](Morita.md#p26) and [semisimplification](Foundations.md#p49) give four approaches. |

The four guides contain dependency diagrams. The arrows below indicate mathematical uses across guides.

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
```

## 01–13 · Modularity, indicators and finiteness

[Proof guide](Modular.md) · [Lean reader](Modular.lean) · [Client tests](../../Tests/InfluentialModular.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [01](Modular.md#p01) | Erik Verlinde, [Fusion rules and modular transformations in 2D conformal field theory](https://doi.org/10.1016/0550-3213(88)90603-7) | Diagonalize fusion matrices and recover multiplicities from the categorical S-matrix. |
| [02](Modular.md#p02) | Cumrun Vafa, [Toward classification of conformal theories](https://doi.org/10.1016/0370-2693(88)91603-6) | Prove finite order of simple twists and, in the modular case, of the multiplicative central charge. |
| [03](Modular.md#p03) | Michael Müger, [On the Structure of Modular Categories](https://arxiv.org/abs/math/0201017v1) | Take the double centralizer and split off a nondegenerate factor by ribbon equivalence. |
| [04](Modular.md#p04) | Kenichi Shimizu, [Non-degeneracy conditions for braided finite tensor categories](https://arxiv.org/abs/1602.06534v2) | Derive a trivial Müger center from factorization without semisimplicity. The converse here is for fusion categories. |
| [05](Modular.md#p05) | Pavel Etingof, [On Vafa's theorem for tensor categories](https://arxiv.org/abs/math/0207007v1) | Bound the twist period by a divisibility relation involving the global dimension. |
| [06](Modular.md#p06) | A. Coste and T. Gannon, [Remarks on Galois symmetry in rational conformal field theories](https://doi.org/10.1016/0370-2693(94)91226-2) | Compute signed Galois permutations and the resulting parity constraint on modular invariants. |
| [07](Modular.md#p07) | Peter Bantay, [The Frobenius–Schur indicator in Conformal Field Theory](https://arxiv.org/abs/hep-th/9610192v2) | Express the second indicator of a simple object in terms of fusion coefficients and twists. |
| [08](Modular.md#p08) | Siu-Hung Ng and Peter Schauenburg, [Higher Frobenius–Schur Indicators for Pivotal Categories](https://arxiv.org/abs/math/0503167v2) | Prove periodicity of pivotal rotation and integrality properties of its traces. |
| [09](Modular.md#p09) | Siu-Hung Ng and Peter Schauenburg, [Frobenius–Schur Indicators and Exponents of Spherical Categories](https://arxiv.org/abs/math/0601012v3) | Relate indicators to induction into the center and characterize the exponent using all objects. |
| [10](Modular.md#p10) | Siu-Hung Ng and Peter Schauenburg, [Congruence Subgroups and Generalized Frobenius–Schur Indicators](https://arxiv.org/abs/0806.2493v3) | Identify the exact congruence level of the linear center action and the projective modular action. |
| [11](Modular.md#p11) | Peter Bantay, [The kernel of the modular representation and the Galois action in RCFT](https://arxiv.org/abs/math/0102149v2) | Compute the intersection of the kernel with Γ₁(N) at the twist level. |
| [12](Modular.md#p12) | Chongying Dong, Xingjun Lin and Siu-Hung Ng, [Congruence Property In Conformal Field Theory](https://arxiv.org/abs/1201.6644v7) | Prove squared Galois symmetry for centers and for ratios of twists in the general modular case. |
| [13](Modular.md#p13) | Paul Bruillard, Siu-Hung Ng, Eric C. Rowell and Zhenghan Wang, [Rank-finiteness for modular categories](https://arxiv.org/abs/1310.7050v3) | Prove the categorical Cauchy theorem and finiteness at bounded rank up to complex ribbon equivalence. |

## 14–26 · Module categories, centers and condensation

[Proof guide](Morita.md) · [Lean reader](Morita.lean) · [Client tests](../../Tests/InfluentialMorita.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [14](Morita.md#p14) | Viktor Ostrik, [Module categories, weak Hopf algebras and modular invariants](https://arxiv.org/abs/math/0111139v1) | Realize indecomposable semisimple module categories by connected separable algebras in the fusion case. |
| [15](Morita.md#p15) | Christopher L. Douglas, Christopher Schommer-Pries and Noah Snyder, [The balanced tensor product of module categories](https://arxiv.org/abs/1406.4204v3) | Construct finite balanced Deligne products and prove exactness under the stated module hypotheses. |
| [16](Morita.md#p16) | Alexei Davydov, [Centre of an algebra](https://arxiv.org/abs/0908.1250v2) | Construct the full center of an algebra and prove invariance under module equivalence. |
| [17](Morita.md#p17) | Michael Müger, [From subfactors to categories and topology II. The quantum double of tensor categories and subfactors](https://arxiv.org/abs/math/0111205v1) | Construct the modular center, compute its dimension in characteristic zero and both Gauss sums over ℂ. |
| [18](Morita.md#p18) | Peter Schauenburg, [The monoidal center construction and bimodules](https://doi.org/10.1016/S0022-4049%2800%2900040-2) | Recover the center of a module category from local modules over the positive central lift. |
| [19](Morita.md#p19) | Alexander Kirillov Jr. and Viktor Ostrik, [On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories](https://arxiv.org/abs/math/0101219v3) | Construct modular local modules and prove that the branching matrix intertwines twists. |
| [20](Morita.md#p20) | Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik, [The Witt group of non-degenerate braided fusion categories](https://arxiv.org/pdf/1009.2117#page=23) | Prove existence and uniqueness of the completely anisotropic representative of a Witt class. |
| [21](Morita.md#p21) | Alexei Davydov, Dmitri Nikshych and Victor Ostrik, [On the structure of the Witt group of braided fusion categories](https://arxiv.org/abs/1109.5558v1) | Construct the homomorphism from the Witt group to the super-Witt group by adjoining sVec. |
| [22](Morita.md#p22) | Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik, [On braided fusion categories I](https://arxiv.org/abs/0906.0620v3) | Recognize pointed centers by a self-centralizing Tannakian subcategory. |
| [23](Morita.md#p23) | Shlomo Gelaki, Deepak Naidu and Dmitri Nikshych, [Centers of graded fusion categories](https://arxiv.org/abs/0905.3117v1) | Recover the center of the neutral component by de-equivariantizing a centralizer. |
| [24](Morita.md#p24) | Deepak Naidu, Dmitri Nikshych and Sarah Witherspoon, [Fusion subcategories of representation categories of twisted quantum doubles of finite groups](https://arxiv.org/abs/0810.0032v2) | Classify fusion subcategories of twisted doubles and compute inclusions and centralizers. |
| [25](Morita.md#p25) | Alexei Davydov and Darren Simmons, [On Lagrangian algebras in group-theoretical braided fusion categories](https://arxiv.org/abs/1603.04650v1) | Describe connected étale and Lagrangian algebras in twisted pointed centers over ℂ. |
| [26](Morita.md#p26) | Liang Kong, [Anyon condensation and tensor categories](https://arxiv.org/abs/1307.8244v7) | Construct the condensed bulk, wall functors and a braided factorization of the wall center. |

## 27–38 · Fusion rules, extensions and categorification

[Proof guide](Fusion.md) · [Lean reader](Fusion.lean) · [Client tests](../../Tests/InfluentialFusion.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [27](Fusion.md#p27) | Pavel Etingof, Dmitri Nikshych and Viktor Ostrik, [On fusion categories](https://arxiv.org/abs/math/0203060v11) | Prove formal rigidity and finiteness of categorifications and tensor functors up to equivalence. |
| [28](Fusion.md#p28) | Shlomo Gelaki and Dmitri Nikshych, [Nilpotent fusion categories](https://arxiv.org/abs/math/0610726v2) | Construct the universal and square-class gradings and deduce integrality for odd global FP dimension. |
| [29](Fusion.md#p29) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [Weakly group-theoretical and solvable fusion categories](https://arxiv.org/abs/0809.3031v2) | Detect Morita equivalence by centers. Prove two-prime solvability for weakly group-theoretical inputs. |
| [30](Fusion.md#p30) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, with an appendix by Ehud Meir, [Fusion categories and homotopy theory](https://arxiv.org/abs/0909.3140v2) | Classify marked extensions through invertible components, obstruction classes and torsors. |
| [31](Fusion.md#p31) | Daisuke Tambara and Shigeru Yamagami, [Tensor Categories with Fusion Rules of Self-Duality for Finite Abelian Groups](https://doi.org/10.1006/jabr.1998.7558) | Recover the bicharacter and scalar from self-duality fusion rules and classify tensor equivalences. |
| [32](Fusion.md#p32) | Victor Ostrik, [On formal codegrees of fusion categories](https://arxiv.org/abs/0810.3242v2) | Prove the d-number condition on formal codegrees of complex fusion categories. |
| [33](Fusion.md#p33) | Pavel Etingof and Shlomo Gelaki, [Reductions of tensor categories modulo primes](https://arxiv.org/abs/1102.2517v1) | Specialize a single associator model away from finitely many primes. Prescribed p-adic lifts remain open. |
| [34](Fusion.md#p34) | Azat M. Gainutdinov, Jonas Haferkamp and Christoph Schweigert, [Davydov–Yetter cohomology, comonads and Ocneanu rigidity](https://arxiv.org/abs/1910.06094v2) | Prove positive-degree vanishing of Davydov–Yetter cohomology for functors between fusion categories in characteristic zero. |
| [35](Fusion.md#p35) | Matthieu Faitg, Azat M. Gainutdinov and Christoph Schweigert, [Davydov–Yetter cohomology and relative homological algebra](https://arxiv.org/abs/2202.12287v4) | Identify conventional cohomology with a relative Ext model for fusion sources. |
| [36](Fusion.md#p36) | Zhengwei Liu, Sébastien Palcoux and Jinsong Wu, [Fusion bialgebras and Fourier analysis](https://arxiv.org/abs/1910.12059v5) | Turn a failed dual Schur inequality into an obstruction to unitary ribbon realizations. |
| [37](Fusion.md#p37) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [On a necessary condition for unitary categorification of fusion rings](https://arxiv.org/abs/2102.13239v2) | Prove higher character inequalities for braided pseudo-unitary realizations. |
| [38](Fusion.md#p38) | A. A. Davydov, [Twisting of monoidal structures](https://arxiv.org/abs/q-alg/9703001v1) | Identify first-order tensorator and associator deformations modulo gauge with H² and H³. |

## 39–50 · Coherence, reconstruction and semisimplification

[Proof guide](Foundations.md) · [Lean reader](Foundations.lean) · [Client tests](../../Tests/InfluentialFoundations.lean)

| No. | Paper | Selected result in Lean |
| --- | --- | --- |
| [39](Foundations.md#p39) | Saunders Mac Lane, [Natural associativity and commutativity](https://www.mscs.dal.ca/~selinger/papers/papers/graphical-bib/public/MacLane-natural-associativity-and-commutativity-1963.pdf#page=6) | Prove coherence of associativity and units and evaluate words to give a monoidal equivalence. |
| [40](Foundations.md#p40) | Joachim Kock, [Elementary remarks on units in monoidal categories](https://arxiv.org/abs/math/0507349) | Compare cancellable units and recover the unique unit map compatible with a tensorator. |
| [41](Foundations.md#p41) | André Joyal and Ross Street, [Braided tensor categories](https://doi.org/10.1016/aima.1993.1055) | Strictify braided categories and classify pointed braided fusion categories via pre-metric groups. |
| [42](Foundations.md#p42) | John C. Baez and Aaron D. Lauda, [Higher-Dimensional Algebra V. 2-Groups](https://arxiv.org/abs/math/0307200) | Classify categorical groups up to equivalence by their groups, modules and third cohomology classes. |
| [43](Foundations.md#p43) | Charles E. Watts, [Intrinsic characterizations of some additive functors](https://doi.org/10.1090/S0002-9939-1960-0118757-0) | Represent right-exact additive functors out of modules preserving direct sums by balanced tensor products. |
| [44](Foundations.md#p44) | Pierre Deligne, [Catégories tannakiennes](https://www.math.columbia.edu/~dejong/tannakian/Deligne-Categories-tannakiennes.pdf#page=55) | Equate the fiber functor, natural dimension and exterior-power criteria in the complex symmetric fusion case. |
| [45](Foundations.md#p45) | Pavel Etingof and Victor Ostrik, [Finite tensor categories](https://arxiv.org/abs/math/0301027v2) | Preserve projectives under dominant quasi-tensor functors and compute the image of the regular object. |
| [46](Foundations.md#p46) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [An analogue of Radford’s S⁴-formula for finite tensor categories](https://arxiv.org/abs/math/0404504v1) | Compare the two double duals by monoidal conjugation with the distinguished object. |
| [47](Foundations.md#p47) | David E. Radford, [The structure of Hopf algebras with a projection](https://doi.org/10.1016/0021-8693(85)90124-3) | Recover a split Hopf projection from its braided coinvariants by bosonization. |
| [48](Foundations.md#p48) | John W. Barrett and Bruce W. Westbury, [Spherical categories](https://arxiv.org/abs/hep-th/9310164v2) | Construct the spherical quotient by negligible morphisms and prove nondegeneracy of its trace over a field. |
| [49](Foundations.md#p49) | Pavel Etingof and Victor Ostrik, [On semisimplification of tensor categories](https://arxiv.org/abs/1801.04409v4) | Classify the simples in the abelian semisimplification and characterize when the result is fusion. |
| [50](Foundations.md#p50) | César Galindo, [On braided and ribbon unitary fusion categories](https://arxiv.org/abs/1209.2022v3) | Prove uniqueness for a fixed dagger and existence for pseudo-unitary inputs with a unitary braiding. |

## Checking the proofs

```powershell
lake build papers.Influential
foreach ($name in 'InfluentialModular','InfluentialMorita','InfluentialFusion','InfluentialFoundations','TraceQuotient') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```

The readers expose original declarations with `#check`. The tests apply them to new inputs and inspect dependencies with `#print axioms`. The [trace quotient test](../../Tests/TraceQuotient.lean) also exercises the linear construction independently of monoidal structure. The four reader tests contain 52, 54, 53 and 73 axiom checks respectively, and the trace quotient test has eight. All 240 checks reported only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The guides follow the [contribution guide](../../CONTRIBUTION.md) and [implementation principles](../../principles.md). When an existing result suffices, the reader points to it directly. For new proofs, import the linked subject module under `CatLib` to use it without loading an entire reader. Examples include [factorization and transparent objects](../../CatLib/TensorCategory/Center/TransparentObjects.lean), [descent of half-braidings](../../CatLib/FusionCategory/Center/LocalDescent.lean), [specialization away from finitely many primes](../../CatLib/FusionCategory/GoodReduction/Existence.lean) and [semisimplification](../../CatLib/TensorCategory/Pivotal/Semisimplification.lean).
