# Crossed product tensor categories

César Galindo · [arXiv:0911.0881v3](https://arxiv.org/abs/0911.0881v3) · [Lean statements](Main.lean) · [axiom checks](../../Tests/CrossedProductGrading.lean)

The results here concern fusion categories over an algebraically closed field. For the matrix construction the field and grading group live in universe $u$, objects in $u+1$ and maps in $u$. The classification of extensions assumes a finite grading group.

## Recognizing and constructing crossed products

A grading is strong exactly when every piece [is the regular left module](../../CatLib/FusionCategory/Grading/RegularComponent.lean) over the neutral category. The converse uses fullness of the orbit functor. For the simple image $X$ of the unit this makes $X ⊗ X^*$ a nonzero retract of the unit.

In the [Brauer–Picard presentation](../../CatLib/FusionCategory/Grading/CrossedExtension.lean), choose a representative in each degree whose left translation onto each product piece is essentially surjective. This test only uses the binary functors. Theorem `crossed_iff` identifies it with strong grading of the realization. Proposition 3.6 in this presentation follows from the fourth obstruction criterion for the reassociation maps. [Restricting the classification](../../CatLib/FusionCategory/Grading/CrossedClassification.lean) gives an equivalence on classes in both directions.

## Coordinates and maps

Choose an invertible $X_g$ in each degree. The functor $V ↦ V ⊗ X_g$ identifies the neutral category with that piece. [Right translation](../../CatLib/TensorCategory/Module/RegularTranslation.lean) in these coordinates gives a tensor autoequivalence $g_*$ and an intertwiner $g_*(V) ⊗ X_g ≅ X_g ⊗ V$. The [factor set](../../CatLib/FusionCategory/Grading/CrossedFrame.lean) is $U(g,h)=(X_g ⊗ X_h) ⊗ X_{gh}^*$. [Cancelling the last line](../../CatLib/FusionCategory/Grading/CrossedComparisons.lean) gives the two comparisons $χ,ω$.

[Transport through a line](../../CatLib/FusionCategory/Grading/OuterTransport.lean) specifies the oplax comparison ψ by moving the two factors successively. [The pentagon on three lines and a final object](../../CatLib/FusionCategory/Grading/OuterPentagon.lean) gives the modification equation for ω when the last input is neutral and [diagram (3.1)](https://arxiv.org/pdf/0911.0881v3#page=9) when it is a line. The indices of the two branches are determined by the inputs. In the notation of the paper the two factors to which $σ_*$ is applied on the long branch are $U_{τ,ρ}$ and $U_{τρ,μ}$. The inner factor on the short branch is $τ_*(U_{ρ,μ})$. The proof uses the [ordinary pentagon](../../CatLib/CategoryTheory/Monoidal/FactorPentagon.lean) and faithfulness of right translation.

[The monoidal structure with tensorator ψ⁻¹](../../CatLib/FusionCategory/Grading/OuterMonoidal.lean) and [pseudonaturality of χ](../../CatLib/FusionCategory/Grading/OuterPseudonatural.lean) complete the verification of the reduced equations. [CrossedSystem.Coherent](../../CatLib/CategoryTheory/Monoidal/CrossedSystem.lean) states them entirely inside a monoidal category. [Frame.system_coherent](../../CatLib/FusionCategory/Grading/CoherentOuterAction.lean) proves §3.4 without requiring the line in degree one to be the tensor unit.

The [category of pairs](../../CatLib/FusionCategory/Grading/CrossedCoordinates.lean) has product
$$[V,g] ⊗ [W,h]=[(V ⊗ g_*(W)) ⊗ U(g,h),gh].$$
The corresponding map is $(f ⊗ g_*(u)) ⊗ 1$. The associator is transported by the tensor comparisons, so the entire pentagon holds. Evaluation on finite sums gives a linear tensor equivalence.

For Theorem 4.1, [restriction](../../CatLib/FusionCategory/Grading/GradedTensorMaps.lean) is an equivalence of groupoids between graded linear tensor functors and degree-preserving linear tensor functors on the pairs, with monoidal natural isomorphisms in both cases. This includes noninvertible functors. The [coordinate formulas](../../CatLib/FusionCategory/Grading/CrossedMaps.lean) give the invertible shifts, the comparison on two lines, the rule for maps and the uniqueness of a 2-cell from its neutral and line components.

## From reduced data to multiplication

Given a coherent system in the neutral category alone, [translation](../../CatLib/CategoryTheory/Monoidal/CrossedSystemTranslation.lean) by a line sends $[Y,h]$ to $[g_*(Y) ⊗ U(g,h), gh]$. The comparison of two translations uses ψ, ω and χ in that order. Its compatibility with a neutral tensor factor follows from pseudonaturality. [The pentagon for three lines acting on a pair](../../CatLib/CategoryTheory/Monoidal/CrossedSystemPentagon.lean) uses the modification equation on the neutral part and (3.1) on the degree. [The full pentagon](../../CatLib/CategoryTheory/Monoidal/CrossedSystemReassociation.lean) and [naturality](../../CatLib/CategoryTheory/Monoidal/CrossedSystemNaturality.lean) then hold for arbitrary pairs. This direction groups $V ⊗ (g_*(W) ⊗ U(g,h))$ on the right.

[Orthogonal sums](../../CatLib/CategoryTheory/Monoidal/CrossedSystemHomogeneous.lean) put the multiplication on tagged objects, including zero maps between different degrees. [Forgetting the tags](../../CatLib/CategoryTheory/Monoidal/CrossedSystemCharts.lean) detects the pentagon. Write $R_{g,h}(Y)=g_*(Y) ⊗ U(g,h)$. For the [tensor unit](../../CatLib/CategoryTheory/Monoidal/CrossedSystemUnit.lean), take a preimage of the unit under $R_{1,1}$ and give it degree one. Its multiplication is invertible and tensoring on either side is fully faithful. This supplies the unitors even without normalization. The [neutral equivalence](../../CatLib/CategoryTheory/Monoidal/CrossedSystemCategory.lean) uses $R_{1,1}$ itself. Its tensor coherence is an instance of the pentagon with one line and three pairs.

[Finite sums of pairs](../../CatLib/FusionCategory/Grading/CrossedSystemRealization.lean) form a fusion category. To split the unit in degrees $g^{-1},g$, choose the unit of the base in degree $g$ and invert right translation by its image under $R_{g^{-1},g}$. This suffices for automatic rigidity and gives an invertible object in every degree. The singleton embedding preserves the neutral equivalence.

Starting with any frame in a strongly graded category, [evaluation in the original grading](../../CatLib/FusionCategory/Grading/CrossedEvaluation.lean) carries the associator defined by ψ, χ and ω to the ambient associator. [The functor on pairs](../../CatLib/FusionCategory/Grading/CrossedAssembly.lean) uses the tensor comparisons given by the chosen lines. After completion, `Frame.recover` gives a graded tensor equivalence and `Frame.recoverIso` identifies its restriction with evaluation on pairs by a monoidal natural isomorphism.

## Functors on generators

[CrossedSystem.Image](../../CatLib/CategoryTheory/Monoidal/CrossedSystemImage.lean) specifies a tensor functor $J$ out of the base, invertible images $L_g$ of the lines, and two comparisons
$J(g_* V) ⊗ L_g ≅ L_g ⊗ J(V), \qquad J(U(g,h)) ⊗ L_{gh} ≅ L_g ⊗ L_h.$
They satisfy naturality and the images of the three equations defining ψ, χ and ω. This formulation evaluates the shifts in the target graded category. The [factorization lemmas](../../CatLib/CategoryTheory/Monoidal/FactorFunctor.lean) keep track of the tensorator of $J$.

[Induction on pairs](../../CatLib/CategoryTheory/Monoidal/CrossedSystemInduction.lean) sends $[V,g]$ to $J(V) ⊗ L_g$. For a linear functor with neutral image and lines in the prescribed degrees, [Mapping.induce](../../CatLib/FusionCategory/Grading/CrossedSystemMaps.lean) gives a graded tensor functor on the entire crossed product. Its restriction agrees with this formula on objects and maps by a monoidal isomorphism.

For two such functors, a [change of generators](../../CatLib/CategoryTheory/Monoidal/CrossedSystemCellCriterion.lean) consists of a monoidal natural isomorphism on the base and an isomorphism on each line, compatible with the crossing and the product. The proof [recovers the base](../../CatLib/CategoryTheory/Monoidal/CrossedSystemCells.lean) by cancelling a line, then shows it is independent of the degree using essential surjectivity of each $R_{g,h}$. The [unit coefficient](../../CatLib/CategoryTheory/Monoidal/CrossedSystemLineUnit.lean) recovers the product square. Cancelling the second line gives the crossing square. Consequently [induction is fully faithful](../../CatLib/FusionCategory/Grading/CrossedSystemMapCells.lean) on the groupoids, including after adjoining finite sums.

For a source with a chosen frame, the generator description is also essentially surjective. [Postcomposition](../../CatLib/CategoryTheory/Monoidal/CrossedSystemPush.lean) transports the crossing and product through any tensor functor, preserving the comparison for pairs. [Frame.generatorEquivalence](../../CatLib/FusionCategory/Grading/CrossedSystemFrame.lean) gives the resulting equivalence with the groupoid of all graded tensor functors out of the original category. Its target can be any graded fusion category.

## Bicategories

[Strongly graded categories](../../CatLib/FusionCategory/Grading/CrossedBicategory.lean) form a bicategory with all graded linear tensor functors and monoidal natural isomorphisms. [OuterSystem.biequivalence](../../CatLib/FusionCategory/Grading/CrossedBiequivalence.lean) uses coherent outer actions as objects and graded functors on their completions as 1-cells. The comparison is strict in this presentation. Local equivalence is immediate by construction. Essential surjectivity follows from `Frame.recover`. The theorem `OuterSystem.onPairs` identifies each hom category with the presentation using only homogeneous pairs.

## Braidings

[Theorem 5.4](../../CatLib/FusionCategory/Grading/CentralBraidingCriterion.lean) gives an equivalence `Frame.reducedClassification` using only equations (5.3)–(5.6). The group must be abelian. Fix a relative half-braiding of each $X_g$ with the neutral component. Such choices are automatic in the presence of an ambient braiding. Fix also the neutral braiding to be extended.

The parameters are two families of monoidal automorphisms of the identity and [exchanges in the neutral Drinfeld center](../../CatLib/FusionCategory/Grading/CenterTables.lean). The lower family uses the inverse of the lower crossing. [Differences of relative half-braidings](../../CatLib/CategoryTheory/Monoidal/RelativeDifference.lean) give the automorphisms. [The two hexagons](../../CatLib/CategoryTheory/Monoidal/FactorBraiding.lean) prescribe the crossings of all homogeneous objects. An intermediate [homogeneous formulation](../../CatLib/FusionCategory/Grading/CentralBraiding.lean) checks agreement on the factors, naturality and both hexagons there. [Extension to sums](../../CatLib/CategoryTheory/Linear/BraidedGenerators.lean) is unique.

[Relative tensor products of crossings](../../CatLib/CategoryTheory/Monoidal/RelativeProductDifference.lean) show that the ambient braiding intertwines the relative central structures on any two invertible objects. The [central factor](../../CatLib/FusionCategory/Grading/CentralFactors.lean) is obtained by tensoring the two lifted lines with the dual of the product line. [Cancellation](../../CatLib/FusionCategory/Grading/CentralExchange.lean) gives an isomorphism in the center with exactly the prescribed underlying exchange. [The two mixed constraints (5.3) and (5.4)](../../CatLib/FusionCategory/Grading/CentralMixedHexagon.lean) follow by comparing the crossings on each side of the factor isomorphism.

[The modification ω](../../CatLib/FusionCategory/Grading/CentralAssociator.lean) also lies in the neutral center. [Both three-generator constraints (5.5) and (5.6)](../../CatLib/FusionCategory/Grading/CentralLineHexagons.lean) follow by writing each branch of the ambient hexagon in the coordinates of the corresponding pair of factors. The [adjacent exchanges](../../CatLib/FusionCategory/Grading/CentralLineSwap.lean) use only t. The [block exchanges](../../CatLib/FusionCategory/Grading/CentralBlockSwap.lean) also use the lower and upper automorphisms, respectively. The product witnesses in the formulas allow the six branches to end in the same degree without imposing skeletal or strict conventions.

For sufficiency, [a half-braiding on generators](../../CatLib/FusionCategory/Grading/GeneratorHalfBraiding.lean) needs two naturality squares. One interchanges a line and a neutral test object. The other multiplies two lines. The mixed equations give these squares for [neutral generators](../../CatLib/FusionCategory/Grading/NeutralGeneratorCrossing.lean). For a line generator, [centrality of the exchange](../../CatLib/FusionCategory/Grading/LineGeneratorCrossing.lean) supplies the first square and [the corresponding three-line equation](../../CatLib/FusionCategory/Grading/LineGeneratorHexagons.lean) supplies the second. Applying this construction to rows and inverse columns gives [compatible half-braidings](../../CatLib/CategoryTheory/Monoidal/FactorHalfBraiding.lean). Their agreement on generator pairs implies agreement everywhere.

## Scope

The action data in the classification retain the homogeneous multiplication and associator, and the local equivalences use tensorators on all pairs. In the bicategorical statement the maps are taken on the completed products. A local equivalence using only the generators of an arbitrary input system remains open.
