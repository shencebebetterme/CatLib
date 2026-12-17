# 52 more papers on fusion and modular categories

[Checked readers](../../papers/README.md) · [Earlier thematic guide](README.md) · [Contribution guide](../../CONTRIBUTION.md)

This is a work list. A row gives a source and a proof target. Links in the progress section lead to Lean statements and describe what remains. A reader can cover part of a paper. Keep the remaining claims open until the corresponding statements have been checked.

I selected papers for results that other proofs can use, especially recognition criteria, structure theorems, invariants and constructions. The order favors existing CatLib tools and short chains of external results within each group. The last column moves from available tools or numbered dependencies to the work needed. For a forward reference, start with the independent part and return to the dependent part after its prerequisite. Conjectures and low-rank case lists are outside the indicated theorem targets.

## Progress

1. [Natale · main targets checked](../../papers/P20111008_Natale_FaithfulSimpleObjects/README.md) · [Lean](../../papers/P20111008_Natale_FaithfulSimpleObjects/Main.lean). Theorems 2.1, 4.1 and 4.7, Corollary 4.4(i), Proposition 4.8, Lemma 5.4(i) and Theorems 5.5 and 6.5 are checked. The guide specifies the universe and field assumptions and remaining secondary statements.
2. [Burciu · main targets checked](../../papers/P20150316_Burciu_BrauerTheorem/README.md) · [Lean](../../papers/P20150316_Burciu_BrauerTheorem/Main.lean). Theorem 3.9 for simple constituents, Proposition 3.14, Theorems 4.1 and 4.2 for faithful simples, and Corollary 4.4 are checked.
3. [Yu · general targets checked](../../papers/P20200103_Yu_SmallGlobalDimensions/README.md) · [Lean](../../papers/P20200103_Yu_SmallGlobalDimensions/Main.lean). Theorem 3.1 and Corollary 3.3 are checked over ℂ.
4. [Gannon–Schopieray · partial](../../papers/P20191227_Gannon_Schopieray_DimensionFields/README.md) · [Lean](../../papers/P20191227_Gannon_Schopieray_DimensionFields/Main.lean). Lemma 1.1 and Propositions 1.3–1.9 are checked with the positivity conditions in the guide. The sharp charge bound is checked for rank coprime to three, and in general assuming linear Galois symmetry. Lemmas 3.2–3.3, 3.6–3.7 and Proposition 3.8 are checked, including conjugation invariance of the Witt subgroups.
5. [Dong–Schopieray · partial](../../papers/P20240722_Dong_Schopieray_NearIntegral/README.md) · [Lean](../../papers/P20240722_Dong_Schopieray_NearIntegral/Main.lean). Section 3.1, Lemma 3.2, Proposition 3.3 and Theorem 3.6 are checked, together with the categorical rank and generator criteria. Lemma 4.1, Lemma 4.8 and Proposition 4.9 establish sphericality, pseudo-unitarity up to Galois conjugacy and the maximal Tannakian subcategory in the nonsymmetric case. Propositions 4.11 and 4.12 are checked via balancing and self-crossing traces. Lemma 4.3 and the rank, Fibonacci fusion rule, modularity and twist in Proposition 4.10 are checked. The braided equivalence with the named model remains open.
6. [Gelaki · Section 3 checked](../../papers/P20160304_Gelaki_ExactFactorizations/README.md) · [Lean](../../papers/P20160304_Gelaki_ExactFactorizations/Main.lean). Lemma 3.2, Corollary 3.3, Remark 3.5, Lemma 3.7, Theorem 3.8 and Corollary 3.9 are checked. Return to Theorem 4.1 after the relative exact sequence duality in paper 26.
7. [Gelaki–Naidu · partial](../../papers/P20070927_Gelaki_Naidu_GroupTheoretical/README.md) · [Lean](../../papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean). Lemma 3.6, Proposition 3.7 and Remark 4.2 are checked on double-coset supports. Proposition 3.5 needs a stronger hypothesis for the lower bound. The reader includes a counterexample in Vec over S₃. Theorem 4.1’s full grading and neutral support, the criterion using the neutral adjoint series, recognition of invertibles and the map to the normalizer quotient are checked. Theorem 5.1 is checked on the actual graded fibres with a normalized stabilizer multiplier. Theorem 5.2 is checked with intrinsic multipliers, the character kernel and the crossed product from any section.
8. [Galindo–Jones · classification checked](../../papers/P20220112_Galindo_Jones_EquivariantSubcategories/README.md) · [Lean](../../papers/P20220112_Galindo_Jones_EquivariantSubcategories/Main.lean). Theorem 4.8 and both parts of Corollary 4.9 are checked, including recovery by induction, the order criterion and the FP dimension formula.
9. [Nikshych · classification checked](../../papers/P20180724_Nikshych_ClassifyingBraidings/README.md) · [Lean](../../papers/P20180724_Nikshych_ClassifyingBraidings/Main.lean). Theorem 2.2 classifies fusion subcategories of Deligne products, including uniqueness up to simultaneous relabelling. Theorem 3.2 gives an equivalence between braidings and transverse fusion subcategories of the center of the prescribed dimension. Theorem 4.1 specializes this equivalence to pairs of gradings for a nondegenerate category, with the crossing on matched pairs from Remark 4.2.
10. [Drinfeld–Gelaki–Nikshych–Ostrik · main targets checked](../../papers/P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/README.md) · [Lean](../../papers/P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/Main.lean). Corollary 4.14, Proposition 6.1 and Corollaries 6.2, 6.7 and 6.8 (including Theorem 1.5) are checked. Theorems 1.1, 6.10 and 6.12 are checked via existence and uniqueness of Hall factors, with braided Deligne splitting one prime at a time. Corollary 6.13 is checked. Theorems 1.2 and 1.3 remain open.
11. [Natale · main theorems checked](../../papers/P20160815_Natale_ModuleEquivalence/README.md) · [Lean](../../papers/P20160815_Natale_ModuleEquivalence/Main.lean). Theorems 1.1 and 1.2 classify module equivalence by corrected conjugacy, using both a scalar equation and an algebra isomorphism. The existing [Ostrik reader · extended](../../papers/P2006_Ostrik_DrinfeldDoubleModules/README.md) · [Lean](../../papers/P2006_Ostrik_DrinfeldDoubleModules/Main.lean). Example 2.1, Proposition 2.1 and Corollary 2.2 for indecomposable modules, the parametrization of Theorem 3.1 and the twisted-double classification in Theorem 3.2 are checked.
12. [Naidu · intrinsic formulation](../../papers/P20060518_Naidu_PointedMorita/README.md) · [Lean](../../papers/P20060518_Naidu_PointedMorita/Main.lean). Theorems 3.4, 4.5, 4.9 and 5.8 are checked using the character extension and triple-product scalars. Comparison with the paper’s explicit coset cochains remains open.
13. [Naidu–Nikshych · main theorems checked](../../papers/P20070504_Naidu_Nikshych_LagrangianSubcategories/README.md) · [Lean](../../papers/P20070504_Naidu_Nikshych_LagrangianSubcategories/Main.lean). Theorems 1.1–1.3 classify complex Lagrangian subcategories by alternating bicharacters and by module classes with pointed dual. Theorem 1.4 and Corollary 1.5 use the general center criterion and the intrinsic formulation of paper 12.
14. [Nikshych–Riepel · stabilizer and order checked](../../papers/P20130919_Nikshych_Riepel_LagrangianGrassmannians/README.md) · [Lean](../../papers/P20130919_Nikshych_Riepel_LagrangianGrassmannians/Main.lean). A module count detects the trivial associator in Remark 7.5. Proposition 7.6 and equation (31) give transitivity and the stabilizer index. Lemma 6.10 identifies the stabilizer with the image of induction. Proposition 6.5 and Corollaries 6.9, 7.7 and 7.8 give the kernel, the H² ⋊ Out stabilizer, the order formula and the case without nontrivial normal abelian subgroups, all in the complex center model. Papers 15–52 are queued.

## Starting points in Lean

* [Gradings](../../CatLib/FusionCategory/Grading.lean), [central series](../../CatLib/FusionCategory/Grading/CentralSeries.lean) and [tensor powers](../../CatLib/FusionCategory/FusionTensorPowers.lean) connect categorical support to [based rings](../../CatLib/FusionRing/PositiveBasis.lean).
* [Fusion categories](../../CatLib/FusionCategory.lean) and [models](../../CatLib/Models.lean) supply subcategories, centers, module categories and explicit examples.
* [Tensor categories](../../CatLib/TensorCategory.lean) and [Hopf algebras](../../CatLib/HopfAlgebra.lean) supply duality, traces and reconstruction.
* [Modular categories](../../CatLib/Modular.lean) and [Witt theory](../../CatLib/Witt.lean) supply modular data, Galois actions and condensation.

## Simple generators, dimensions and grading

| No. | Paper | Theorem targets | Prerequisites → next step |
| ---: | --- | --- | --- |
| 1 | Natale, [Faithful simple objects, orders and gradings of fusion categories](https://arxiv.org/abs/1110.1686) | Detect generators by universal degrees in nilpotent categories, then analyze generalized Tambara–Yamagami categories and modularization. | Central series, adjoint components, tensor powers → commutator closure and support of powers |
| 2 | Burciu, [On an analogue of a Brauer theorem for fusion categories](https://arxiv.org/abs/1503.04601) | Prove the Brauer criterion and identify the index of a faithful simple with the size of the universal group. | 1, positive bases → peripheral spectrum and period |
| 3 | Yu, [Pre-modular fusion categories of small global dimensions](https://arxiv.org/abs/2001.00785) | Prove global dimension divisibility for fusion subcategories. | Dimension quotients, formal codegrees → Galois norms |
| 4 | Gannon–Schopieray, [Algebraic number fields generated by Frobenius-Perron dimensions in fusion rings](https://arxiv.org/abs/1912.12260) | Construct the dimensional grading, bound the central charge and relate dimension fields to Witt classes. | Square-class gradings, Vafa bounds → intermediate fields |
| 5 | Dong–Schopieray, [Near-integral fusion](https://arxiv.org/abs/2407.15955) | Characterize near-integral fusion rules and their braided realizations. | Subcategory lattices, characters → maximal-rank kernels |
| 6 | Gelaki, [Exact factorizations and extensions of fusion categories](https://arxiv.org/abs/1603.01568) | Characterize exact factorizations by simple products and relate them to extensions. | Subcategory products, relative tensor products → dual sequences in 26 |
| 7 | Gelaki–Naidu, [Some properties of group-theoretical categories](https://arxiv.org/abs/0709.4326) | Compute double-coset gradings, simples and invertibles in group-theoretical categories. | Pointed bimodules → support and stabilizers |
| 8 | Galindo–Jones, [Equivariant fusion subcategories](https://arxiv.org/abs/2111.09116) | Parametrize fusion subcategories of equivariantizations. | Equivariant objects and stabilizers → compatible trivializations |
| 9 | Nikshych, [Classifying braidings on fusion categories](https://arxiv.org/abs/1801.06125) | Identify braidings with transverse subcategories of the center. | Center, Lagrangian algebras → transversality test |
| 10 | Drinfeld et al., [Group-theoretical properties of nilpotent modular categories](https://arxiv.org/abs/0704.0195) | Split nilpotent braided categories into prime-power factors and recognize group-theoretical modular categories. | Central series, Müger decomposition → Sylow factors |

## Pointed categories, modules and Morita equivalence

| No. | Paper | Theorem targets | Prerequisites → next step |
| ---: | --- | --- | --- |
| 11 | Natale, [On the Equivalence of Module Categories over a Group-Theoretical Fusion Category](https://arxiv.org/abs/1608.04435) | Detect equivalence by twisted conjugation and a scalar coboundary. | [Ostrik](../../papers/P2006_Ostrik_DrinfeldDoubleModules/README.md), 7 → explicit cochain transport |
| 12 | Naidu, [Categorical Morita equivalence for group-theoretical categories](https://arxiv.org/abs/math/0605530) | Detect categorical Morita equivalence of pointed categories. | 11 → pointed dual and its associator |
| 13 | Naidu–Nikshych, [Lagrangian subcategories and braided tensor equivalences of twisted quantum doubles of finite groups](https://arxiv.org/abs/0705.0665) | Classify Lagrangians in twisted doubles and derive braided equivalence criteria. | 12, twisted centralizers → alternating bicharacters |
| 14 | Nikshych–Riepel, [Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories](https://arxiv.org/abs/1309.5026) | Determine the action on categorical Lagrangians and compute Brauer–Picard groups. | 13 → orbits and stabilizers |
| 15 | Davydov–Simmons, [Third Cohomology and Fusion Categories](https://arxiv.org/abs/1704.02401) | Compute Lagrangian extensions and relate them to pointed twisted centers. | Metric groups, 13 → abelian cohomology |
| 16 | Davydov–Nikshych, [The Picard crossed module of a braided tensor category](https://arxiv.org/abs/1202.0061) | Construct the Picard crossed module and identify its boundary via the center. | Invertible modules → coherence of the actions |
| 17 | Kong–Runkel, [Morita classes of algebras in modular tensor categories](https://arxiv.org/abs/0708.1897) | Detect Morita equivalence of simple nondegenerate algebras by their full centers. | Full center, local modules → reconstruction |
| 18 | Galindo, [Clifford theory for tensor categories](https://arxiv.org/abs/0902.1088) | Induce module categories along strong gradings and recover them from stabilizers. | Graded components → transitive module decomposition |
| 19 | Galindo, [Crossed product tensor categories](https://arxiv.org/abs/0911.0881) | Describe crossed products by coherent action data. | 18 → realizations and equivalences |
| 20 | Etingof–Gelaki, [Isocategorical groups](https://arxiv.org/abs/math/0007196) | Characterize isocategorical groups by twisting. | Tannaka reconstruction → normal abelian subgroups and twists |

## Functors, monads and exact sequences

| No. | Paper | Theorem targets | Prerequisites → next step |
| ---: | --- | --- | --- |
| 21 | McCurdy–Street, [What Separable Frobenius Monoidal Functors Preserve](https://arxiv.org/abs/0904.3449) | Characterize diagram preservation by separable Frobenius functors. | Frobenius functors → connected diagrams |
| 22 | Bruguières–Virelizier, [Hopf monads](https://arxiv.org/abs/math/0604180) | Relate antipodes to rigidity of the module category of a bimonad. | Duality and monads → lifted evaluations |
| 23 | Bruguières–Lack–Virelizier, [Hopf monads on monoidal categories](https://arxiv.org/abs/1003.1920) | Characterize Hopf monads using fusion operators and Hopf adjunctions. | 22 → invertible fusion maps |
| 24 | Bruguières–Virelizier, [The double of a Hopf monad](https://arxiv.org/abs/0812.2443) | Construct the double monad and identify its modules with the center. | 22, coends → distributive law |
| 25 | Bruguières–Natale, [Exact sequences of tensor categories](https://arxiv.org/abs/1006.0569) | Describe exact sequences through normal tensor functors, Hopf monads and central algebras. | 22, dominance → normality and kernel |
| 26 | Etingof–Gelaki, [Exact sequences of tensor categories with respect to a module category](https://arxiv.org/abs/1504.01300) | Prove dimension and duality criteria for exact sequences relative to a module. | 25, exact modules → dual sequence |
| 27 | Bruguières–Natale, [Central Exact Sequences of Tensor Categories, Equivariantization and Applications](https://arxiv.org/abs/1112.3135) | Recognize equivariantizations through central exact sequences. | 25 → group scheme actions |
| 28 | Basak–Gelaki, [Exact factorizations and extensions of finite tensor categories](https://arxiv.org/abs/2202.07701) | Extend factorization and its duality with extensions to finite tensor categories. | 6, 26 → projective covers |
| 29 | Bruguières, [Hopf polyads](https://arxiv.org/abs/1511.04639) | Lift Hopf polyads and recover the center of a graded tensor category. | 23, relative center → polyad modules |
| 30 | Flake–Laugwitz–Posur, [Projection formulas and induced functors on centers of monoidal categories](https://arxiv.org/abs/2402.10094) | Lift right adjoints to braided lax monoidal functors on centers. | Projection maps → half-braiding coherence |

## Indicators, characters and exponents

| No. | Paper | Theorem targets | Prerequisites → next step |
| ---: | --- | --- | --- |
| 31 | Shimizu, [The pivotal cover and Frobenius-Schur indicators](https://arxiv.org/abs/1309.4539) | Construct the pivotal cover and extend indicators to nonpivotal categories. | Pivotalization, rotation → universal property |
| 32 | Shimizu, [The monoidal center and the character algebra](https://arxiv.org/abs/1504.01178) | Embed the character ring into class functions and detect semisimplicity. | Adjoint algebra, ends → internal characters |
| 33 | Shimizu, [Integrals for finite tensor categories](https://arxiv.org/abs/1702.02425) | Construct categorical integrals, prove the Maschke criterion and extend indicators. | 32 → categorical cointegrals |
| 34 | Shimizu, [Further results on the structure of (co)ends in finite tensor categories](https://arxiv.org/abs/1801.02493) | Construct module class functions and compare them under Morita duality. | 32, exact modules → module ends |
| 35 | Shimizu, [The relative modular object and Frobenius extensions of finite Hopf algebras](https://arxiv.org/abs/1412.0211) | Compute the relative modular object from distinguished objects and apply it to Hopf extensions. | Radford duality → comparison of adjoints |
| 36 | Etingof–Gelaki, [On the exponent of finite-dimensional Hopf algebras](https://arxiv.org/abs/math/9812151) | Identify the exponent with Drinfeld element order and prove the twist invariance and dimension bound. | Hopf doubles → iterated coproducts |
| 37 | Etingof–Gelaki, [On the quasi-exponent of finite-dimensional Hopf algebras](https://arxiv.org/abs/math/0109196) | Prove finiteness and twist invariance for the quasi-exponent. | 36 → unipotent part |
| 38 | Kashina–Sommerhäuser–Zhu, [On Higher Frobenius-Schur Indicators](https://arxiv.org/abs/math/0311199) | Relate indicators to exponent and index and deduce the Hopf Cauchy theorem. | 36, indicator traces → cyclic operators |
| 39 | Schauenburg, [A Higher Frobenius-Schur Indicator Formula for Group-Theoretical Fusion Categories](https://arxiv.org/abs/1502.02906) | Express group-theoretical indicators using finite-group and cocycle data. | 7, 31 → adapted cocycles |
| 40 | Turaev–Vainerman, [The Tambara-Yamagami categories and 3-manifold invariants](https://arxiv.org/abs/1009.1798) | Recover odd-order Tambara–Yamagami data from state sums. | Gauss sums, state sums → lens space evaluation |

## Braiding, modularity and deeper inputs

| No. | Paper | Theorem targets | Prerequisites → next step |
| ---: | --- | --- | --- |
| 41 | Etingof–Rowell–Witherspoon, [Braid group representations from twisted quantum doubles of finite groups](https://arxiv.org/abs/math/0703274) | Prove braid images of twisted doubles are finite. | Twisted doubles → monomial actions |
| 42 | Naidu–Rowell, [A finiteness property for braided fusion categories](https://arxiv.org/abs/0903.4157) | Establish property F in the families proved in the paper. Keep the general conjecture separate. | 41 → transfer along braided constructions |
| 43 | Green–Nikshych, [On the braid group representations coming from weakly group-theoretical fusion categories](https://arxiv.org/abs/1911.02633) | Prove property F for weakly group-theoretical braided fusion categories. | 42, gauging → finite-image descent |
| 44 | Natale, [A Jordan–Hölder theorem for weakly group-theoretical fusion categories](https://arxiv.org/abs/1506.00250) | Prove Jordan–Hölder invariance for weakly group-theoretical fusion categories. | De-equivariantization → comparison of composition series |
| 45 | Natale, [The core of a weakly group-theoretical braided fusion category](https://arxiv.org/abs/1704.03523) | Decompose the core of a weakly group-theoretical braided category and detect solvability. | 10, symmetric subcategories → core decomposition |
| 46 | Natale, [On weakly group-theoretical non-degenerate braided fusion categories](https://arxiv.org/abs/1301.6078) | Show Witt classes of weakly group-theoretical nondegenerate categories are generated by pointed and Ising classes. | 45, Witt reduction → anisotropic factors |
| 47 | Bruillard et al., [Fermionic Modular Categories and the 16-fold Way](https://arxiv.org/abs/1603.09294) | Establish the fermionic quotient Verlinde rules and study modular extensions. Distinguish the sixteen-fold conjecture. | Super Witt theory, Verlinde → fermion orbits |
| 48 | Ng et al., [Higher central charges and Witt groups](https://arxiv.org/abs/2002.03570) | Prove Witt invariance of signatures, recover higher central charges and exhibit infinitely many Ising square roots. | Higher Gauss sums → signatures and quantum group examples |
| 49 | Schopieray, [Norm, trace, and formal codegrees of fusion categories](https://arxiv.org/abs/2005.13760) | Prove fixed-norm finiteness and control formal codegrees with square-free norm. | Formal codegrees, rigidity → small totally positive integers |
| 50 | Ng–Wang–Zhang, [Modular categories with transitive Galois actions](https://arxiv.org/abs/2007.01366) | Decompose transitive modular categories and identify their prime factors. | Galois action, Verlinde → modular representations and quantum group realization |

| 51 | Reutter, [Uniqueness of unitary structure for unitarizable fusion categories](https://arxiv.org/abs/1906.09710) | Prove uniqueness of unitary structures on unitarizable fusion categories. | Dagger structures → polar decomposition of monoidal equivalences |
| 52 | Calegari–Morrison–Snyder, [Cyclotomic integers, fusion categories, and subfactors](https://arxiv.org/abs/1004.0665) | Restrict small fusion dimensions and principal graphs by cyclotomicity. | Cyclotomic integers → trace estimates and effective enumeration |
