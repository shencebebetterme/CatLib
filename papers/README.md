# Research papers

See the [52-paper expansion plan](../docs/papers/Expansion.md) for upcoming theorems and proof dependencies.

Browse by date below, find [results by subject](../results/README.md), follow the [thematic reading guide](../docs/papers/README.md),
or compare [Grothendieck rings in ranks two through four](../docs/papers/GrothendieckRings.md).
Each title opens a paper folder. **Lean** opens its entry point and **Guide** describes the proof coverage.

[2020s](#2020s) · [2010s](#2010s) · [2000s](#2000s) · [1990s](#1990s) · [1980s](#1980s) · [1970s](#1970s) · [1960s](#1960s)

## Using a paper

Import an individual reader with `import papers.P1988_Verlinde_FusionRulesAndModularTransformations.Main`.
Use `import papers` for the [complete list of default imports](../papers.lean).
The exhaustive rank-four census is separate. To include it, import
`papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Full`.

## Adding a paper

- Name the folder `PYYYYMMDD_Surname_Surname_ShortTitle`. Use the first posting date, surnames in source order and a short, recognizable title. Keep the prefix stable across revisions. If the day is unavailable, use `PYYYYMM`. Older entries may use `PYYYY`. For four or more authors use the first surname followed by `EtAl`. Use ASCII letters, digits and underscores so Lean can import the folder directly.
- Start with a single `Main.lean`. Import proofs from `CatLib` and use `#check` in paper order. Add an `Impl/` directory only for substantial paper-specific proofs or computations, keeping `Main.lean` as the entry point. Add notes or a `README.md` as needed.
- Add the import to [papers.lean](../papers.lean) and a row below. Keep revisions of one paper together.

## 2020s

Dates link to the source record when available. They follow the first posting, except for the editions of Kong and Galindo dated by revision in the reading guide.

| Date | Authors | Paper | Files |
| --- | --- | --- | --- |
| [2026-12-16](https://hexagonmath.org/2612.02792v2) | Ce Shen | [A Hierarchy of Fusion Categories by Pivotal Height](P20261216_Shen_PivotalHeight/) | [Lean](P20261216_Shen_PivotalHeight/Main.lean) · [Guide](P20261216_Shen_PivotalHeight/README.md) |
| [2026-12-13](https://hexagonmath.org/2612.01644v3) | Sebastian Burciu, Sébastien Palcoux and Ce Shen | [Frobenius divisibility for fusion categories and their module categories](P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/) | [Lean](P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Main.lean) · [Guide](P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/README.md) |
| [2026-12-13](https://hexagonmath.org/2612.01769v1) | Quan Chen | [Pivotal and spherical structures on fusion 2-categories](P20261213_Chen_PivotalFusion2Categories/) | [Lean](P20261213_Chen_PivotalFusion2Categories/Main.lean) · [Guide](P20261213_Chen_PivotalFusion2Categories/README.md) |
| [2026-12-13](https://hexagonmath.org/2612.01691v2) | Hanlin Lin, Yilong Wang and Hao Zheng | [Pivotal and spherical structures on fusion categories](P20261213_Lin_Wang_Zheng_PivotalAndSpherical/) | [Lean](P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Main.lean) · [Guide](P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md) |
| [2026-12-12](https://hexagonmath.org/2612.01445v2) | Huixuan He, Zhengwei Liu and Sébastien Palcoux | [The Morita class of the Fibonacci Hecke category of type A₃](P20261212_He_Liu_Palcoux_FibonacciHeckeA3/) | [Lean](P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Main.lean) · [Guide](P20261212_He_Liu_Palcoux_FibonacciHeckeA3/README.md) |
| [2026-11-19](https://hexagonmath.org/2611.00645v2) | Jingcheng Dong, Sébastien Palcoux and Arnaud Plessis | [Grothendieck rings of fusion categories of rank four](P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/) | [Lean](P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Main.lean) · [Guide](../docs/papers/GrothendieckRings.md#proof-coverage) |
| [2026-11-19](https://hexagonmath.org/2611.00641v1) | Sébastien Palcoux | [Grothendieck rings of complex fusion categories of rank two](P20261119_Palcoux_GrothendieckRingsRank2/) | [Lean](P20261119_Palcoux_GrothendieckRingsRank2/Main.lean) · [Guide](../docs/papers/GrothendieckRings.md#proof-coverage) |
| [2026-11-19](https://hexagonmath.org/2611.00642v1) | Sébastien Palcoux | [Grothendieck rings of complex fusion categories of rank three](P20261119_Palcoux_GrothendieckRingsRank3/) | [Lean](P20261119_Palcoux_GrothendieckRingsRank3/Main.lean) · [Guide](../docs/papers/GrothendieckRings.md#proof-coverage) |
| [2024-12-19](https://arxiv.org/abs/2412.15019) | Thibault D. Décoppet and Sean Sanford | [Compact Semisimple Tensor 2-Categories are Morita Connected](P20241219_Decoppet_Sanford_MoritaConnectedness/) | [Lean](P20241219_Decoppet_Sanford_MoritaConnectedness/Main.lean) · [Guide](../docs/papers/Structural.md#p106) |
| [2024-12-06](https://arxiv.org/abs/1209.2022v3) | César Galindo | [On braided and ribbon unitary fusion categories](P20241206_Galindo_UnitaryFusionCategories/) | [Lean](P20241206_Galindo_UnitaryFusionCategories/Main.lean) · [Guide](../docs/papers/Foundations.md#p50) |
| [2024-11-08](https://arxiv.org/abs/2411.05907) | Thibault D. Décoppet, Peter Huston, Theo Johnson-Freyd, Dmitri Nikshych, David Penneys, Julia Plavnik, David Reutter and Matthew Yu | [The Classification of Fusion 2-Categories](P20241108_DecoppetEtAl_ClassificationOfFusion2Categories/) | [Lean](P20241108_DecoppetEtAl_ClassificationOfFusion2Categories/Main.lean) · [Guide](../docs/papers/Structural.md#p108) |
| [2024-07-22](https://arxiv.org/abs/2407.15955) | Jingcheng Dong and Andrew Schopieray | [Near-integral fusion](P20240722_Dong_Schopieray_NearIntegral/) | [Lean](P20240722_Dong_Schopieray_NearIntegral/Main.lean) · [Guide](P20240722_Dong_Schopieray_NearIntegral/README.md) |
| [2024-03-05](https://arxiv.org/abs/2403.03211) | Thibault Didier Décoppet | [Extension Theory and Fermionic Strongly Fusion 2-Categories](P20240305_Decoppet_FermionicExtensions/) | [Lean](P20240305_Decoppet_FermionicExtensions/Main.lean) · [Guide](../docs/papers/Structural.md#p107) |
| [2023-11-28](https://arxiv.org/abs/2311.16827) | Thibault D. Décoppet | [On the Dualizability of Fusion 2-Categories](P20231128_Decoppet_DualizabilityOfFusion2Categories/) | [Lean](P20231128_Decoppet_DualizabilityOfFusion2Categories/Main.lean) · [Guide](../docs/papers/Structural.md#p105) |
| [2023-07-06](https://arxiv.org/abs/2307.02843) | Thibault D. Décoppet and Hao Xu | [Local Modules in Braided Monoidal 2-Categories](P20230706_Decoppet_Xu_LocalModules/) | [Lean](P20230706_Decoppet_Xu_LocalModules/Main.lean) · [Guide](../docs/papers/HigherCondensation.md#p100) |
| [2023-06-13](https://arxiv.org/abs/2306.08117) | Thibault D. Décoppet and Matthew Yu | [Fiber 2-Functors and Tambara-Yamagami Fusion 2-Categories](P20230613_Decoppet_Yu_Fiber2Functors/) | [Lean](P20230613_Decoppet_Yu_Fiber2Functors/Main.lean) · [Guide](../docs/papers/PointedHigher.md#p104) |
| [2022-11-09](https://arxiv.org/abs/2211.04917) | Thibault D. Décoppet | [Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories](P20221109_Decoppet_DrinfeldCenters/) | [Lean](P20221109_Decoppet_DrinfeldCenters/Main.lean) · [Guide](../docs/papers/HigherCenters.md#p97) |
| [2022-08-18](https://arxiv.org/abs/2208.08722) | Thibault D. Décoppet | [The Morita Theory of Fusion 2-Categories](P20220818_Decoppet_MoritaTheoryOfFusion2Categories/) | [Lean](P20220818_Decoppet_MoritaTheoryOfFusion2Categories/Main.lean) · [Guide](../docs/papers/HigherAlgebra.md#p93) |
| [2022-05-13](https://arxiv.org/abs/2205.06453) | Thibault D. Décoppet | [Rigid and Separable Algebras in Fusion 2-Categories](P20220513_Decoppet_RigidAndSeparableAlgebras/) | [Lean](P20220513_Decoppet_RigidAndSeparableAlgebras/Main.lean) · [Guide](../docs/papers/HigherAlgebra.md#p92) |
| [2022-02-24](https://arxiv.org/abs/2202.12287v4) | Matthieu Faitg, Azat M. Gainutdinov and Christoph Schweigert | [Davydov–Yetter cohomology and relative homological algebra](P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra/) | [Lean](P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra/Main.lean) · [Guide](../docs/papers/Fusion.md#p35) |
| [2022-01-12](https://arxiv.org/abs/2111.09116v2) | César Galindo and Corey Jones | [Equivariant fusion subcategories](P20220112_Galindo_Jones_EquivariantSubcategories/) | [Lean](P20220112_Galindo_Jones_EquivariantSubcategories/Main.lean) · [Guide](P20220112_Galindo_Jones_EquivariantSubcategories/README.md) |
| [2021-11-09](https://arxiv.org/abs/1307.8244v7) | Liang Kong | [Anyon condensation and tensor categories](P20211109_Kong_AnyonCondensation/) | [Lean](P20211109_Kong_AnyonCondensation/Main.lean) · [Guide](../docs/papers/Morita.md#p26) |
| [2021-07-23](https://arxiv.org/abs/2107.11037) | Thibault D. Décoppet | [Finite Semisimple Module 2-Categories](P20210723_Decoppet_SemisimpleModule2Categories/) | [Lean](P20210723_Decoppet_SemisimpleModule2Categories/Main.lean) · [Guide](../docs/papers/HigherAlgebra.md#p91) |
| [2021-05-31](https://arxiv.org/abs/2105.15167) | Theo Johnson-Freyd and David Reutter | [Minimal nondegenerate extensions](P20210531_JohnsonFreyd_Reutter_MinimalNondegenerateExtensions/) | [Lean](P20210531_JohnsonFreyd_Reutter_MinimalNondegenerateExtensions/Main.lean) · [Guide](../docs/papers/HigherCenters.md#p98) |
| [2021-05-25](https://arxiv.org/abs/2105.12010) | Quan Chen, Roberto Hernández Palomares, Corey Jones and David Penneys | [Q-system completion for C* 2-categories](P20210525_ChenEtAl_QSystemCompletion/) | [Lean](P20210525_ChenEtAl_QSystemCompletion/Main.lean) · [Guide](../docs/papers/StateSum.md#p110) |
| [2021-02-26](https://arxiv.org/abs/2102.13239v2) | Pavel Etingof, Dmitri Nikshych and Victor Ostrik | [On a necessary condition for unitary categorification of fusion rings](P20210226_Etingof_Nikshych_Ostrik_UnitaryCategorification/) | [Lean](P20210226_Etingof_Nikshych_Ostrik_UnitaryCategorification/Main.lean) · [Guide](../docs/papers/Fusion.md#p37) |
| [2020-12-31](https://arxiv.org/abs/2012.15774) | Thibault D. Décoppet | [Multifusion Categories and Finite Semisimple 2-Categories](P20201231_Decoppet_MultifusionCategories/) | [Lean](P20201231_Decoppet_MultifusionCategories/Main.lean) · [Guide](../docs/papers/Higher.md#p88) |
| [2020-10-15](https://arxiv.org/abs/2010.07950) | Theo Johnson-Freyd and Matthew Yu | [Fusion 2-categories with no line operators are grouplike](P20201015_JohnsonFreyd_Yu_GrouplikeFusion2Categories/) | [Lean](P20201015_JohnsonFreyd_Yu_GrouplikeFusion2Categories/Main.lean) · [Guide](../docs/papers/PointedHigher.md#p101) |
| [2020-06-14](https://arxiv.org/abs/2006.08022) | Alexei Davydov and Dmitri Nikshych | [Braided Picard groups and graded extensions of braided tensor categories](P20200614_Davydov_Nikshych_BraidedPicardGroups/) | [Lean](P20200614_Davydov_Nikshych_BraidedPicardGroups/Main.lean) · [Guide](../docs/papers/HigherCondensation.md#p99) |
| [2020-01-03](https://arxiv.org/abs/2001.00785) | Zhiqiang Yu | [Pre-modular fusion categories of small global dimensions](P20200103_Yu_SmallGlobalDimensions/) | [Lean](P20200103_Yu_SmallGlobalDimensions/Main.lean) · [Guide](P20200103_Yu_SmallGlobalDimensions/README.md) |

## 2010s

| Year | Authors | Paper | Files |
| --- | --- | --- | --- |
| [2019-12-27](https://arxiv.org/abs/1912.12260) | Terry Gannon and Andrew Schopieray | [Algebraic number fields generated by Frobenius-Perron dimensions in fusion rings](P20191227_Gannon_Schopieray_DimensionFields/) | [Lean](P20191227_Gannon_Schopieray_DimensionFields/Main.lean) · [Guide](P20191227_Gannon_Schopieray_DimensionFields/README.md) |
| 2019 | Sebastian Burciu and Sonia Natale | [Fusion rules of equivariantizations of fusion categories](P2019_Burciu_Natale_FusionRulesOfEquivariantizations/) | [Lean](P2019_Burciu_Natale_FusionRulesOfEquivariantizations/Main.lean) · [Guide](../docs/papers/Symmetry.md#p61) |
| 2019 | Pavel Etingof and Victor Ostrik | [On semisimplification of tensor categories](P2019_Etingof_Ostrik_Semisimplification/) | [Lean](P2019_Etingof_Ostrik_Semisimplification/Main.lean) · [Guide](../docs/papers/Foundations.md#p49) |
| 2019 | Azat M. Gainutdinov, Jonas Haferkamp and Christoph Schweigert | [Davydov–Yetter cohomology, comonads and Ocneanu rigidity](P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology/) | [Lean](P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology/Main.lean) · [Guide](../docs/papers/Fusion.md#p34) |
| 2019 | Davide Gaiotto and Theo Johnson-Freyd | [Condensations in higher categories](P2019_Gaiotto_JohnsonFreyd_Condensations/) | [Lean](P2019_Gaiotto_JohnsonFreyd_Condensations/Main.lean) · [Guide](../docs/papers/Higher.md#p86) |
| 2019 | Liang Kong, Yin Tian and Shan Zhou | [The center of monoidal 2-categories in 3+1D Dijkgraaf-Witten Theory](P2019_Kong_Tian_Zhou_DijkgraafWittenCenter/) | [Lean](P2019_Kong_Tian_Zhou_DijkgraafWittenCenter/Main.lean) · [Guide](../docs/papers/PointedHigher.md#p103) |
| 2019 | Zhengwei Liu, Sébastien Palcoux and Jinsong Wu | [Fusion bialgebras and Fourier analysis](P2019_Liu_Palcoux_Wu_FusionBialgebras/) | [Lean](P2019_Liu_Palcoux_Wu_FusionBialgebras/Main.lean) · [Guide](../docs/papers/Fusion.md#p36) |
| [2018-07-24](https://arxiv.org/abs/1801.06125v2) | Dmitri Nikshych | [Classifying braidings on fusion categories](P20180724_Nikshych_ClassifyingBraidings/) | [Lean](P20180724_Nikshych_ClassifyingBraidings/Main.lean) · [Guide](P20180724_Nikshych_ClassifyingBraidings/README.md) |
| 2018 | Christopher L. Douglas and David J. Reutter | [Fusion 2-categories and a state-sum invariant for 4-manifolds](P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/) | [Lean](P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/Main.lean) · [Guide](P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/README.md) |
| 2018 | Christopher L. Douglas, Christopher Schommer-Pries and Noah Snyder | [The balanced tensor product of module categories](P2018_Douglas_SchommerPries_Snyder_BalancedTensorProduct/) | [Lean](P2018_Douglas_SchommerPries_Snyder_BalancedTensorProduct/Main.lean) · [Guide](../docs/papers/Morita.md#p15) |
| 2018 | Siu-Hung Ng, Andrew Schopieray and Yilong Wang | [Higher Gauss sums of modular categories](P2018_Ng_Schopieray_Wang_HigherGaussSums/) | [Lean](P2018_Ng_Schopieray_Wang_HigherGaussSums/Main.lean) · [Guide](../docs/papers/Topology.md#p69) |
| 2018 | Victor Ostrik | [Remarks on global dimensions of fusion categories](P2018_Ostrik_GlobalDimensions/) | [Lean](P2018_Ostrik_GlobalDimensions/Main.lean) · [Guide](../docs/papers/Classification.md#p56) |
| 2018 | Hongyu Wang, Yingcheng Li, Yuting Hu and Yidun Wan | [Gapped Boundary Theory of the Twisted Gauge Theory Model of Three-Dimensional Topological Orders](P2018_WangEtAl_GappedBoundaryTheory/) | [Lean](P2018_WangEtAl_GappedBoundaryTheory/Main.lean) · [Guide](../docs/papers/StateSum.md#p113) |
| [2017-04-07](https://arxiv.org/abs/1704.02401v2) | Alexei Davydov and Darren Simmons | [Third Cohomology and Fusion Categories](P20170407_Davydov_Simmons_ThirdCohomology/) | [Lean](P20170407_Davydov_Simmons_ThirdCohomology/Main.lean) · [Guide](P20170407_Davydov_Simmons_ThirdCohomology/README.md) |
| 2016 | Shawn X. Cui, César Galindo, Julia Yael Plavnik and Zhenghan Wang | [On Gauging Symmetry of Modular Categories](P2016_CuiEtAl_GaugingSymmetry/) | [Lean](P2016_CuiEtAl_GaugingSymmetry/Main.lean) · [Guide](../docs/papers/Symmetry.md#p64) |
| 2016 | Alexei Davydov and Darren Simmons | [On Lagrangian algebras in group-theoretical braided fusion categories](P2016_Davydov_Simmons_LagrangianAlgebras/) | [Lean](P2016_Davydov_Simmons_LagrangianAlgebras/Main.lean) · [Guide](../docs/papers/Morita.md#p25) |
| 2016 | Kenichi Shimizu | [Non-degeneracy conditions for braided finite tensor categories](P2016_Shimizu_NondegeneracyConditions/) | [Lean](P2016_Shimizu_NondegeneracyConditions/Main.lean) · [Guide](../docs/papers/Modular.md#p04) |
| [2016-08-15](https://arxiv.org/abs/1608.04435) | Sonia Natale | [On the Equivalence of Module Categories over a Group-Theoretical Fusion Category](P20160815_Natale_ModuleEquivalence/) | [Lean](P20160815_Natale_ModuleEquivalence/Main.lean) · [Guide](P20160815_Natale_ModuleEquivalence/README.md) |
| [2016-03-04](https://arxiv.org/abs/1603.01568) | Shlomo Gelaki | [Exact factorizations and extensions of fusion categories](P20160304_Gelaki_ExactFactorizations/) | [Lean](P20160304_Gelaki_ExactFactorizations/Main.lean) · [Guide](P20160304_Gelaki_ExactFactorizations/README.md) |
| [2015-03-16](https://arxiv.org/abs/1503.04601) | Sebastian Burciu | [On an analogue of a Brauer theorem for fusion categories](P20150316_Burciu_BrauerTheorem/) | [Lean](P20150316_Burciu_BrauerTheorem/Main.lean) · [Guide](P20150316_Burciu_BrauerTheorem/README.md) |
| 2014 | Xiao-Wu Chen | [A note on separable functors and monads](P2014_Chen_SeparableFunctorsAndMonads/) | [Lean](P2014_Chen_SeparableFunctorsAndMonads/Main.lean) · [Guide](../docs/papers/Higher.md#p85) |
| 2014 | Hannah K. Larson | [Pseudo-unitary non-self-dual fusion categories of rank 4](P2014_Larson_NonSelfDualRank4/) | [Lean](P2014_Larson_NonSelfDualRank4/Main.lean) · [Guide](../docs/papers/Classification.md#p53) |
| 2014 | Yidun Wan, Juven Wang and Huan He | [Twisted Gauge Theory Model of Topological Phases in Three Dimensions](P2014_Wan_Wang_He_TwistedGaugeTheory/) | [Lean](P2014_Wan_Wang_He_TwistedGaugeTheory/Main.lean) · [Guide](../docs/papers/StateSum.md#p112) |
| [2013-09-19](https://arxiv.org/abs/1309.5026) | Dmitri Nikshych and Brianna Riepel | [Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories](P20130919_Nikshych_Riepel_LagrangianGrassmannians/) | [Lean](P20130919_Nikshych_Riepel_LagrangianGrassmannians/Main.lean) · [Guide](P20130919_Nikshych_Riepel_LagrangianGrassmannians/README.md) |
| 2013 | Paul Bruillard, Siu-Hung Ng, Eric C. Rowell and Zhenghan Wang | [Rank-finiteness for modular categories](P2013_BruillardEtAl_RankFiniteness/) | [Lean](P2013_BruillardEtAl_RankFiniteness/Main.lean) · [Guide](../docs/papers/Modular.md#p13) |
| 2013 | Victor Ostrik | [Pivotal fusion categories of rank 3](P2013_Ostrik_PivotalFusionCategoriesRank3/) | [Lean](P2013_Ostrik_PivotalFusionCategoriesRank3/Main.lean) · [Guide](../docs/papers/Classification.md#p52) |
| 2012 | John W. Barrett, Catherine Meusburger and Gregor Schaumann | [Gray categories with duals and their diagrams](P2012_Barrett_Meusburger_Schaumann_GrayCategoriesWithDuals/) | [Lean](P2012_Barrett_Meusburger_Schaumann_GrayCategoriesWithDuals/Main.lean) · [Guide](../docs/papers/StateSum.md#p109) |
| 2012 | Chongying Dong, Xingjun Lin and Siu-Hung Ng | [Congruence Property In Conformal Field Theory](P2012_Dong_Lin_Ng_CongruenceProperty/) | [Lean](P2012_Dong_Lin_Ng_CongruenceProperty/Main.lean) · [Guide](../docs/papers/Modular.md#p12) |
| 2012 | Ignacio López Franco | [Tensor products of finitely cocomplete and abelian categories](P2012_LopezFranco_TensorProducts/) | [Lean](P2012_LopezFranco_TensorProducts/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p72) |
| [2012-02-01](https://arxiv.org/abs/1202.0061) | Alexei Davydov and Dmitri Nikshych | [The Picard crossed module of a braided tensor category](P20120201_Davydov_Nikshych_PicardCrossedModule/) | [Lean](P20120201_Davydov_Nikshych_PicardCrossedModule/Main.lean) · [Guide](P20120201_Davydov_Nikshych_PicardCrossedModule/README.md) |
| [2011-10-08](https://arxiv.org/abs/1110.1686) | Sonia Natale | [Faithful simple objects, orders and gradings of fusion categories](P20111008_Natale_FaithfulSimpleObjects/) | [Lean](P20111008_Natale_FaithfulSimpleObjects/Main.lean) · [Guide](P20111008_Natale_FaithfulSimpleObjects/README.md) |
| 2011 | Alexei Davydov, Dmitri Nikshych and Victor Ostrik | [On the structure of the Witt group of braided fusion categories](P2011_Davydov_Nikshych_Ostrik_StructureOfWittGroup/) | [Lean](P2011_Davydov_Nikshych_Ostrik_StructureOfWittGroup/Main.lean) · [Guide](../docs/papers/Morita.md#p21) |
| 2011 | Pavel Etingof and Shlomo Gelaki | [Reductions of tensor categories modulo primes](P2011_Etingof_Gelaki_ReductionModuloPrimes/) | [Lean](P2011_Etingof_Gelaki_ReductionModuloPrimes/Main.lean) · [Guide](../docs/papers/Fusion.md#p33) |
| 2011 | Nick Gurski | [Loop spaces, and coherence for monoidal and braided monoidal bicategories](P2011_Gurski_LoopSpacesAndCoherence/) | [Lean](P2011_Gurski_LoopSpacesAndCoherence/Main.lean) · [Guide](../docs/papers/HigherCenters.md#p95) |
| 2011 | Micah Blake McCurdy | [Graphical Methods for Tannaka Duality of Weak Bialgebras and Weak Hopf Algebras in Arbitrary Braided Monoidal Categories](P2011_McCurdy_GraphicalTannakaDuality/) | [Lean](P2011_McCurdy_GraphicalTannakaDuality/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p74) |
| 2011 | Daniel Schäppi | [The formal theory of Tannaka duality](P2011_Schappi_FormalTannakaDuality/) | [Lean](P2011_Schappi_FormalTannakaDuality/Main.lean) · [Guide](../docs/papers/HigherCenters.md#p96) |
| [2010-03-09](https://arxiv.org/abs/1003.1920) | Alain Bruguières, Steve Lack and Alexis Virelizier | [Hopf monads on monoidal categories](P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/) | [Lean](P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/Main.lean) · [Guide](P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/README.md) |
| 2010 | Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik | [The Witt group of non-degenerate braided fusion categories](P2010_DavydovEtAl_WittGroup/) | [Lean](P2010_DavydovEtAl_WittGroup/Main.lean) · [Guide](../docs/papers/Morita.md#p20) |
| 2010 | Alexei Davydov | [Centre of an algebra](P2010_Davydov_CentreOfAnAlgebra/) | [Lean](P2010_Davydov_CentreOfAnAlgebra/Main.lean) · [Guide](../docs/papers/Morita.md#p16) |
| 2010 | Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik | [On braided fusion categories I](P2010_DrinfeldEtAl_BraidedFusionCategoriesI/) | [Lean](P2010_DrinfeldEtAl_BraidedFusionCategoriesI/Main.lean) · [Guide](../docs/papers/Morita.md#p22) |

## 2000s

| Year | Authors | Paper | Files |
| --- | --- | --- | --- |
| [2009-11-04](https://arxiv.org/abs/0911.0881) | César Galindo | [Crossed product tensor categories](P20091104_Galindo_CrossedProducts/) | [Lean](P20091104_Galindo_CrossedProducts/Main.lean) · [Guide](P20091104_Galindo_CrossedProducts/README.md) |
| [2009-04-22](https://arxiv.org/abs/0904.3449) | Micah Blake McCurdy and Ross Street | [What Separable Frobenius Monoidal Functors Preserve](P20090422_McCurdy_Street_FrobeniusInvariance/) | [Lean](P20090422_McCurdy_Street_FrobeniusInvariance/Main.lean) · [Guide](P20090422_McCurdy_Street_FrobeniusInvariance/README.md) |
| [2009-02-06](https://arxiv.org/abs/0902.1088) | César Galindo | [Clifford theory for tensor categories](P20090206_Galindo_CliffordTheory/) | [Lean](P20090206_Galindo_CliffordTheory/Main.lean) · [Guide](P20090206_Galindo_CliffordTheory/README.md) |
| 2009 | Pavel Etingof, Dmitri Nikshych and Victor Ostrik, with an appendix by Ehud Meir | [Fusion categories and homotopy theory](P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy/) | [Lean](P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy/Main.lean) · [Guide](../docs/papers/Fusion.md#p30) |
| 2009 | Shlomo Gelaki, Deepak Naidu and Dmitri Nikshych | [Centers of graded fusion categories](P2009_Gelaki_Naidu_Nikshych_CentersOfGradedFusionCategories/) | [Lean](P2009_Gelaki_Naidu_Nikshych_CentersOfGradedFusionCategories/Main.lean) · [Guide](../docs/papers/Morita.md#p23) |
| 2009 | Deepak Naidu, Dmitri Nikshych and Sarah Witherspoon | [Fusion subcategories of representation categories of twisted quantum doubles of finite groups](P2009_Naidu_Nikshych_Witherspoon_TwistedQuantumDoubles/) | [Lean](P2009_Naidu_Nikshych_Witherspoon_TwistedQuantumDoubles/Main.lean) · [Guide](../docs/papers/Morita.md#p24) |
| 2008 | Brian Day and Craig Pastro | [Note on Frobenius monoidal functors](P2008_Day_Pastro_FrobeniusMonoidalFunctors/) | [Lean](P2008_Day_Pastro_FrobeniusMonoidalFunctors/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p73) |
| 2008 | Pavel Etingof, Dmitri Nikshych and Victor Ostrik | [Weakly group-theoretical and solvable fusion categories](P2008_Etingof_Nikshych_Ostrik_WeaklyGroupTheoretical/) | [Lean](P2008_Etingof_Nikshych_Ostrik_WeaklyGroupTheoretical/Main.lean) · [Guide](../docs/papers/Fusion.md#p29) |
| 2008 | Siu-Hung Ng and Peter Schauenburg | [Congruence Subgroups and Generalized Frobenius–Schur Indicators](P2008_Ng_Schauenburg_CongruenceSubgroups/) | [Lean](P2008_Ng_Schauenburg_CongruenceSubgroups/Main.lean) · [Guide](../docs/papers/Modular.md#p10) |
| 2008 | Victor Ostrik | [On formal codegrees of fusion categories](P2008_Ostrik_FormalCodegrees/) | [Lean](P2008_Ostrik_FormalCodegrees/Main.lean) · [Guide](../docs/papers/Fusion.md#p32) |
| [2007-09-27](https://arxiv.org/abs/0709.4326) | Shlomo Gelaki and Deepak Naidu | [Some properties of group-theoretical categories](P20070927_Gelaki_Naidu_GroupTheoretical/) | [Lean](P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean) · [Guide](P20070927_Gelaki_Naidu_GroupTheoretical/README.md) |
| [2007-08-14](https://arxiv.org/abs/0708.1897) | Liang Kong and Ingo Runkel | [Morita classes of algebras in modular tensor categories](P20070814_Kong_Runkel_MoritaClasses/) | [Lean](P20070814_Kong_Runkel_MoritaClasses/Main.lean) · [Guide](P20070814_Kong_Runkel_MoritaClasses/README.md) |
| [2007-05-04](https://arxiv.org/abs/0705.0665) | Deepak Naidu and Dmitri Nikshych | [Lagrangian subcategories and braided tensor equivalences of twisted quantum doubles of finite groups](P20070504_Naidu_Nikshych_LagrangianSubcategories/) | [Lean](P20070504_Naidu_Nikshych_LagrangianSubcategories/Main.lean) · [Guide](P20070504_Naidu_Nikshych_LagrangianSubcategories/README.md) |
| [2007-04-02](https://arxiv.org/abs/0704.0195v2) | Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik | [Group-theoretical properties of nilpotent modular categories](P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/) | [Lean](P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/Main.lean) · [Guide](P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/README.md) |
| 2007 | Eugenia Cheng and Nick Gurski | [The periodic table of n-categories for low dimensions II. Degenerate tricategories](P2007_Cheng_Gurski_DegenerateTricategories/) | [Lean](P2007_Cheng_Gurski_DegenerateTricategories/Main.lean) · [Guide](../docs/papers/Higher.md#p90) |
| 2007 | Eric Rowell, Richard Stong and Zhenghan Wang | [On classification of modular tensor categories](P2007_Rowell_Stong_Wang_ClassificationOfModularCategories/) | [Lean](P2007_Rowell_Stong_Wang_ClassificationOfModularCategories/Main.lean) · [Guide](../docs/papers/Classification.md#p57) |
| 2006 | Shlomo Gelaki and Dmitri Nikshych | [Nilpotent fusion categories](P2006_Gelaki_Nikshych_NilpotentFusionCategories/) | [Lean](P2006_Gelaki_Nikshych_NilpotentFusionCategories/Main.lean) · [Guide](../docs/papers/Fusion.md#p28) |
| 2006 | Deepak Naidu | [Categorical Morita equivalence for group-theoretical categories](P20060518_Naidu_PointedMorita/) | [Lean](P20060518_Naidu_PointedMorita/Main.lean) · [Guide](P20060518_Naidu_PointedMorita/README.md) |
| [2006-04-08](https://arxiv.org/abs/math/0604180) | Alain Bruguières and Alexis Virelizier | [Hopf monads](P20060408_Bruguieres_Virelizier_HopfMonads/) | [Lean](P20060408_Bruguieres_Virelizier_HopfMonads/Main.lean) · [Guide](P20060408_Bruguieres_Virelizier_HopfMonads/README.md) |
| 2006 | André Joyal and Joachim Kock | [Weak units and homotopy 3-types](P2006_Joyal_Kock_WeakUnits/) | [Lean](P2006_Joyal_Kock_WeakUnits/Main.lean) · [Guide](../docs/papers/Higher.md#p89) |
| 2006 | Joachim Kock | [Elementary remarks on units in monoidal categories](P2006_Kock_UnitsInMonoidalCategories/) | [Lean](P2006_Kock_UnitsInMonoidalCategories/Main.lean) · [Guide](../docs/papers/Foundations.md#p40) |
| 2006 | Siu-Hung Ng and Peter Schauenburg | [Frobenius–Schur Indicators and Exponents of Spherical Categories](P2006_Ng_Schauenburg_IndicatorsAndExponents/) | [Lean](P2006_Ng_Schauenburg_IndicatorsAndExponents/Main.lean) · [Guide](../docs/papers/Modular.md#p09) |
| 2006 | Viktor Ostrik | [Module categories over the Drinfeld double of a finite group](P2006_Ostrik_DrinfeldDoubleModules/) | [Lean](P2006_Ostrik_DrinfeldDoubleModules/Main.lean) · [Guide](../docs/papers/Symmetry.md#p58) |
| 2005 | Siu-Hung Ng and Peter Schauenburg | [Higher Frobenius–Schur Indicators for Pivotal Categories](P2005_Ng_Schauenburg_HigherIndicators/) | [Lean](P2005_Ng_Schauenburg_HigherIndicators/Main.lean) · [Guide](../docs/papers/Modular.md#p08) |
| 2005 | Simon Willerton | [The twisted Drinfeld double of a finite group via gerbes and finite groupoids](P2005_Willerton_TwistedDrinfeldDouble/) | [Lean](P2005_Willerton_TwistedDrinfeldDouble/Main.lean) · [Guide](../docs/papers/Symmetry.md#p59) |
| 2004 | John C. Baez and Aaron D. Lauda | [Higher-Dimensional Algebra V. 2-Groups](P2004_Baez_Lauda_TwoGroups/) | [Lean](P2004_Baez_Lauda_TwoGroups/Main.lean) · [Guide](../docs/papers/Foundations.md#p42) |
| 2004 | Josep Elgueta | [A strict totally coordinatized version of Kapranov and Voevodsky’s 2-category 2Vect](P2004_Elgueta_Coordinatized2Vect/) | [Lean](P2004_Elgueta_Coordinatized2Vect/Main.lean) · [Guide](../docs/papers/Higher.md#p84) |
| 2004 | Josep Elgueta | [Representation theory of 2-groups on finite dimensional 2-vector spaces](P2004_Elgueta_RepresentationsOf2Groups/) | [Lean](P2004_Elgueta_RepresentationsOf2Groups/Main.lean) · [Guide](../docs/papers/PointedHigher.md#p102) |
| 2004 | Pavel Etingof, Dmitri Nikshych and Victor Ostrik | [An analogue of Radford’s S⁴-formula for finite tensor categories](P2004_Etingof_Nikshych_Ostrik_RadfordFormula/) | [Lean](P2004_Etingof_Nikshych_Ostrik_RadfordFormula/Main.lean) · [Guide](../docs/papers/Foundations.md#p46) |
| 2004 | Alexander Kirillov Jr. | [On G-equivariant modular categories](P2004_Kirillov_EquivariantModularCategories/) | [Lean](P2004_Kirillov_EquivariantModularCategories/Main.lean) · [Guide](../docs/papers/Symmetry.md#p63) |
| 2004 | Michael Müger | [Galois extensions of braided tensor categories and braided crossed G-categories](P2004_Muger_GaloisExtensions/) | [Lean](P2004_Muger_GaloisExtensions/Main.lean) · [Guide](../docs/papers/Symmetry.md#p62) |
| 2003 | Pavel Etingof, Shlomo Gelaki and Viktor Ostrik | [Classification of fusion categories of dimension pq](P2003_Etingof_Gelaki_Ostrik_DimensionPQ/) | [Lean](P2003_Etingof_Gelaki_Ostrik_DimensionPQ/Main.lean) · [Guide](../docs/papers/Classification.md#p55) |
| 2003 | Pavel Etingof and Victor Ostrik | [Finite tensor categories](P2003_Etingof_Ostrik_FiniteTensorCategories/) | [Lean](P2003_Etingof_Ostrik_FiniteTensorCategories/Main.lean) · [Guide](../docs/papers/Foundations.md#p45) |
| 2002 | Pavel Etingof, Dmitri Nikshych and Viktor Ostrik | [On fusion categories](P2002_Etingof_Nikshych_Ostrik_OnFusionCategories/) | [Lean](P2002_Etingof_Nikshych_Ostrik_OnFusionCategories/Main.lean) · [Guide](../docs/papers/Fusion.md#p27) |
| 2002 | Pavel Etingof | [On Vafa's theorem for tensor categories](P2002_Etingof_VafaTheorem/) | [Lean](P2002_Etingof_VafaTheorem/Main.lean) · [Guide](../docs/papers/Modular.md#p05) |
| 2002 | Michael Müger | [On the Structure of Modular Categories](P2002_Muger_StructureOfModularCategories/) | [Lean](P2002_Muger_StructureOfModularCategories/Main.lean) · [Guide](../docs/papers/Modular.md#p03) |
| 2002 | Viktor Ostrik | [Fusion categories of rank 2](P2002_Ostrik_FusionCategoriesRank2/) | [Lean](P2002_Ostrik_FusionCategoriesRank2/Main.lean) · [Guide](../docs/papers/Classification.md#p51) |
| 2002 | Peter Schauenburg | [Two characterizations of finite quasi-Hopf algebras](P2002_Schauenburg_FiniteQuasiHopfAlgebras/) | [Lean](P2002_Schauenburg_FiniteQuasiHopfAlgebras/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p78) |
| 2002 | Jacob Siehler | [Near-group categories](P2002_Siehler_NearGroupCategories/) | [Lean](P2002_Siehler_NearGroupCategories/Main.lean) · [Guide](../docs/papers/Classification.md#p54) |
| 2001 | Peter Bantay | [The kernel of the modular representation and the Galois action in RCFT](P2001_Bantay_KernelOfModularRepresentation/) | [Lean](P2001_Bantay_KernelOfModularRepresentation/Main.lean) · [Guide](../docs/papers/Modular.md#p11) |
| 2001 | Alexander Kirillov Jr. and Viktor Ostrik | [On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories](P2001_Kirillov_Ostrik_McKayCorrespondence/) | [Lean](P2001_Kirillov_Ostrik_McKayCorrespondence/Main.lean) · [Guide](../docs/papers/Morita.md#p19) |
| 2001 | Michael Müger | [From subfactors to categories and topology II. The quantum double of tensor categories and subfactors](P2001_Muger_QuantumDouble/) | [Lean](P2001_Muger_QuantumDouble/Main.lean) · [Guide](../docs/papers/Morita.md#p17) |
| 2001 | Viktor Ostrik | [Module categories, weak Hopf algebras and modular invariants](P2001_Ostrik_ModuleCategories/) | [Lean](P2001_Ostrik_ModuleCategories/Main.lean) · [Guide](../docs/papers/Morita.md#p14) |
| 2001 | Peter Schauenburg | [The monoidal center construction and bimodules](P2001_Schauenburg_MonoidalCenterAndBimodules/) | [Lean](P2001_Schauenburg_MonoidalCenterAndBimodules/Main.lean) · [Guide](../docs/papers/Morita.md#p18) |
| 2000 | Peter Bantay | [On generalizations of Verlinde's formula](P2000_Bantay_VerlindeGeneralizations/) | [Lean](P2000_Bantay_VerlindeGeneralizations/Main.lean) · [Guide](../docs/papers/Topology.md#p68) |
| 2000 | Antoine Coste, Terry Gannon and Philippe Ruelle | [Finite Group Modular Data](P2000_Coste_Gannon_Ruelle_FiniteGroupModularData/) | [Lean](P2000_Coste_Gannon_Ruelle_FiniteGroupModularData/Main.lean) · [Guide](../docs/papers/Symmetry.md#p60) |
| [2000-07-31](https://arxiv.org/abs/math/0007196) | Pavel Etingof and Shlomo Gelaki | [Isocategorical groups](P20000731_Etingof_Gelaki_IsocategoricalGroups/) | [Lean](P20000731_Etingof_Gelaki_IsocategoricalGroups/Main.lean) · [Guide](P20000731_Etingof_Gelaki_IsocategoricalGroups/README.md) |

## 1990s

| Year | Authors | Paper | Files |
| --- | --- | --- | --- |
| 1998 | John W. Barrett and Bruce W. Westbury | [Spherical categories](P1998_Barrett_Westbury_SphericalCategories/) | [Lean](P1998_Barrett_Westbury_SphericalCategories/Main.lean) · [Guide](../docs/papers/Foundations.md#p48) |
| 1998 | Tom Leinster | [Basic Bicategories](P1998_Leinster_BasicBicategories/) | [Lean](P1998_Leinster_BasicBicategories/Main.lean) · [Guide](../docs/papers/Higher.md#p83) |
| 1998 | Marco Mackaay | [Spherical 2-categories and 4-manifold invariants](P1998_Mackaay_Spherical2Categories/) | [Lean](P1998_Mackaay_Spherical2Categories/Main.lean) · [Guide](../docs/papers/StateSum.md#p111) |
| 1998 | Daisuke Tambara and Shigeru Yamagami | [Tensor Categories with Fusion Rules of Self-Duality for Finite Abelian Groups](P1998_Tambara_Yamagami_SelfDualFusionRules/) | [Lean](P1998_Tambara_Yamagami_SelfDualFusionRules/Main.lean) · [Guide](../docs/papers/Fusion.md#p31) |
| 1997 | A. A. Davydov | [Twisting of monoidal structures](P1997_Davydov_TwistingMonoidalStructures/) | [Lean](P1997_Davydov_TwistingMonoidalStructures/Main.lean) · [Guide](../docs/papers/Fusion.md#p38) |
| 1996 | Peter Bantay | [The Frobenius–Schur indicator in Conformal Field Theory](P1996_Bantay_FrobeniusSchurIndicator/) | [Lean](P1996_Bantay_FrobeniusSchurIndicator/Main.lean) · [Guide](../docs/papers/Modular.md#p07) |
| 1995 | John C. Baez and Martin Neuchl | [Higher-Dimensional Algebra I: Braided Monoidal 2-Categories](P1995_Baez_Neuchl_BraidedMonoidal2Categories/) | [Lean](P1995_Baez_Neuchl_BraidedMonoidal2Categories/Main.lean) · [Guide](../docs/papers/HigherCenters.md#p94) |
| 1994 | Arnaud Beauville | [Conformal blocks, fusion rules and the Verlinde formula](P1994_Beauville_ConformalBlocks/) | [Lean](P1994_Beauville_ConformalBlocks/Main.lean) · [Guide](../docs/papers/Topology.md#p66) |
| 1994 | A. Coste and T. Gannon | [Remarks on Galois symmetry in rational conformal field theories](P1994_Coste_Gannon_GaloisSymmetry/) | [Lean](P1994_Coste_Gannon_GaloisSymmetry/Main.lean) · [Guide](../docs/papers/Modular.md#p06) |
| 1994 | Volodymyr Lyubashenko | [Invariants of 3-manifolds and projective representations of mapping class groups via quantum groups at roots of unity](P1994_Lyubashenko_MappingClassGroups/) | [Lean](P1994_Lyubashenko_MappingClassGroups/Main.lean) · [Guide](../docs/papers/Topology.md#p67) |
| 1993 | André Joyal and Ross Street | [Braided tensor categories](P1993_Joyal_Street_BraidedTensorCategories/) | [Lean](P1993_Joyal_Street_BraidedTensorCategories/Main.lean) · [Guide](../docs/papers/Foundations.md#p41) |
| 1992 | Shahn Majid | [Tannaka–Krein theorem for quasi-Hopf algebras and other results](P1992_Majid_QuasiHopfTannakaKrein/) | [Lean](P1992_Majid_QuasiHopfTannakaKrein/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p75) |
| 1991 | N. Reshetikhin and V. G. Turaev | [Invariants of 3-manifolds via link polynomials and quantum groups](P1991_Reshetikhin_Turaev_ThreeManifoldInvariants/) | [Lean](P1991_Reshetikhin_Turaev_ThreeManifoldInvariants/Main.lean) · [Guide](../docs/papers/Topology.md#p70) |
| 1990 | Pierre Deligne | [Catégories tannakiennes](P1990_Deligne_CategoriesTannakiennes/) | [Lean](P1990_Deligne_CategoriesTannakiennes/Main.lean) · [Guide](../docs/papers/Foundations.md#p44) |

## 1980s

| Year | Authors | Paper | Files |
| --- | --- | --- | --- |
| 1989 | Vladimir G. Drinfeld | [Quasi-Hopf algebras](P1989_Drinfeld_QuasiHopfAlgebras/) | [Lean](P1989_Drinfeld_QuasiHopfAlgebras/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p77) |
| 1989 | Gregory Moore and Nathan Seiberg | [Classical and quantum conformal field theory](P1989_Moore_Seiberg_ClassicalAndQuantumCFT/) | [Lean](P1989_Moore_Seiberg_ClassicalAndQuantumCFT/Main.lean) · [Guide](../docs/papers/Topology.md#p65) |
| 1989 | W. D. Nichols and M. B. Zoeller | [A Hopf algebra freeness theorem](P1989_Nichols_Zoeller_HopfAlgebraFreeness/) | [Lean](P1989_Nichols_Zoeller_HopfAlgebraFreeness/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p79) |
| 1988 | Richard G. Larson and David E. Radford | [Finite-dimensional cosemisimple Hopf algebras in characteristic 0 are semisimple](P1988_Larson_Radford_CosemisimpleHopfAlgebras/) | [Lean](P1988_Larson_Radford_CosemisimpleHopfAlgebras/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p80) |
| 1988 | Cumrun Vafa | [Toward classification of conformal theories](P1988_Vafa_ClassificationOfConformalTheories/) | [Lean](P1988_Vafa_ClassificationOfConformalTheories/Main.lean) · [Guide](../docs/papers/Modular.md#p02) |
| 1988 | Erik Verlinde | [Fusion rules and modular transformations in 2D conformal field theory](P1988_Verlinde_FusionRulesAndModularTransformations/) | [Lean](P1988_Verlinde_FusionRulesAndModularTransformations/Main.lean) · [Guide](../docs/papers/Modular.md#p01) |
| 1987 | Vladimir G. Drinfeld | [Quantum groups](P1987_Drinfeld_QuantumGroups/) | [Lean](P1987_Drinfeld_QuantumGroups/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p76) |
| 1985 | David E. Radford | [The structure of Hopf algebras with a projection](P1985_Radford_HopfAlgebrasWithProjection/) | [Lean](P1985_Radford_HopfAlgebrasWithProjection/Main.lean) · [Guide](../docs/papers/Foundations.md#p47) |

## 1970s

| Year | Authors | Paper | Files |
| --- | --- | --- | --- |
| 1977 | Mitsuhiro Takeuchi | [Morita theorems for categories of comodules](P1977_Takeuchi_ComoduleMoritaTheorems/) | [Lean](P1977_Takeuchi_ComoduleMoritaTheorems/Main.lean) · [Guide](../docs/papers/Reconstruction.md#p71) |
| 1974 | G. M. Kelly and Ross Street | [Review of the elements of 2-categories](P1974_Kelly_Street_ElementsOf2Categories/) | [Lean](P1974_Kelly_Street_ElementsOf2Categories/Main.lean) · [Guide](../docs/papers/Higher.md#p82) |

## 1960s

| Year | Authors | Paper | Files |
| --- | --- | --- | --- |
| 1967 | Jean Bénabou | [Introduction to bicategories](P1967_Benabou_IntroductionToBicategories/) | [Lean](P1967_Benabou_IntroductionToBicategories/Main.lean) · [Guide](../docs/papers/Higher.md#p81) |
| 1963 | Saunders Mac Lane | [Natural associativity and commutativity](P1963_MacLane_NaturalAssociativity/) | [Lean](P1963_MacLane_NaturalAssociativity/Main.lean) · [Guide](../docs/papers/Foundations.md#p39) |
| 1960 | Charles E. Watts | [Intrinsic characterizations of some additive functors](P1960_Watts_AdditiveFunctors/) | [Lean](P1960_Watts_AdditiveFunctors/Main.lean) · [Guide](../docs/papers/Foundations.md#p43) |
