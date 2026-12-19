# The Picard crossed module of a braided tensor category

Alexei Davydov and Dmitri Nikshych · [preprint](https://arxiv.org/abs/1202.0061v1) · [Lean reader](Main.lean) · [axiom checks](../../Tests/PicardCrossedModule.lean)

## Theorem 4.1 on equivalence classes

[MoritaClasses](../../CatLib/TensorCategory/Center/MoritaClasses.lean) proves a bijection for finite tensor categories C and D over an algebraically closed field. The source consists of finite exact C-modules equipped with an equivalence from the tensor reverse of D to the module dual. Representatives are identified by equivalence of bimodule categories. The target consists of linear braided equivalences Z(C) ≃ Z(D) modulo monoidal natural isomorphism.

The [forward map](../../CatLib/TensorCategory/Center/TranslationEquivalence.lean) is characterized by the two central translations. [Recovery](../../CatLib/TensorCategory/Center/TranslationRecovery.lean) uses both action equations. For [injectivity](../../CatLib/TensorCategory/Center/TranslationUniqueness.lean), reconstruction first gives an equivalence of left modules. The right translations then differ by [conjugation](../../CatLib/TensorCategory/Center/TranslationIntertwiner.lean). Adjusting the equivalence by the resulting invertible endofunctor makes it a bimodule equivalence.

For D = C, [BrauerPicard](../../CatLib/TensorCategory/Center/BrauerPicard.lean) takes the inverse of left-to-right transport to match (44). It transports the group structure along the bijection. Independently, `transport_product` proves that any bimodule relative tensor product with its balanced universal property induces composition on the centers. Thus `mul_of_product` identifies every such product with the transported multiplication. This leaves existence of relative products for arbitrary representatives as a separate question.

## Detecting inner tensor equivalences

For the injectivity argument in Theorem 4.1, let U forget half-braidings. If a tensor equivalence K of a finite tensor category over an algebraically closed field satisfies U ≅ U ⋙ K monoidally, then K is inner. [The proof](../../CatLib/TensorCategory/Center/InnerDescent.lean) constructs an invertible m with a tensor-compatible natural isomorphism K(X) ⊗ m ≅ m ⊗ X. The resulting isomorphism from the identity functor to X ↦ mᘁ ⊗ K(X) ⊗ m uses the contraction of the two middle factors.

* [Natural operations](../../CatLib/TensorCategory/Center/CanonicalOperations.lean) on the regular module detect zero and interpolate on simples. Transport along the comparison with K gives a [character of the canonical algebra](../../CatLib/TensorCategory/Center/CanonicalCharacter.lean), realized by an [invertible simple object](../../CatLib/TensorCategory/Module/ActionEnd/RegularScalar.lean).
* The [projection formula](../../CatLib/TensorCategory/Center/InnerCrossing.lean) reduces naturality on arbitrary maps between underlying central objects to the character identity. [Descent through epimorphisms](../../CatLib/CategoryTheory/Abelian/EpiDescent.lean) extends the isomorphism to every object. Cancelling the tensor product of two covers gives the tensor law.

## Realizing a prescribed equivalence of centers

[Theorem 4.1](https://arxiv.org/pdf/1202.0061v1#page=16), realization direction. [`CentralEnd.realize_translation`](../../CatLib/TensorCategory/Center/TranslationRealization.lean) works for finite tensor categories C and B over an algebraically closed field. Given a linear braided equivalence E from Z(C) to Z(B), it constructs a finite exact indecomposable C-module M and a tensor equivalence from the tensor reverse of B to the module dual. This gives M its right B-action. For every central object Z, the proof identifies Z acting on the left with E(Z) acting on the right. It checks naturality in both inputs, both module equations and the tensor equation.

* [Canonical descent](../../CatLib/TensorCategory/Center/CanonicalDescent.lean) starts from an embedding of the transported canonical algebra into the canonical algebra. Equality of FP dimensions gives an algebra isomorphism. [Free induction](../../CatLib/TensorCategory/Center/FiniteInduction.lean) identifies the underlying functor and [uniqueness of braided lifts](../../CatLib/TensorCategory/Center/FiniteBraidedLift.lean) recovers the prescribed equivalence using epimorphic covers.
* [The exact module](../../CatLib/TensorCategory/Center/PrescribedMorita.lean) comes from a simple quotient of the underlying algebra. Its full center gives the required embedding. This uses the finite Morita criterion with a specified comparison throughout.
* [Reversal of tensor order](../../CatLib/CategoryTheory/Monoidal/CenterOppositeTransport.lean) transports the half-braidings and tensorators across the equivalence. The [comparison of center actions](../../CatLib/TensorCategory/Center/MoritaTransport.lean) then gives the [coherent translations](../../CatLib/TensorCategory/Center/MoritaComparison.lean) on M.

## Picard classes and the positive stabilizer

[Theorem 4.3](https://arxiv.org/pdf/1202.0061v1#page=17), underlying bijection. For a braided finite tensor category over an algebraically closed field, [`DualModuleCategory.realize_stabilizer`](../../CatLib/TensorCategory/Center/InductionRealization.lean) constructs a finite exact indecomposable module for every linear braided symmetry of the center tensor-trivializable on the positive section. Both induction functors are equivalences. The right action is monoidally isomorphic to negative induction, and the normalized symmetry is the prescribed class.

To handle tensor order, [UndoExchange](../../CatLib/FusionCategory/Center/UndoExchange.lean) solves $A E A ≅ H$ for the prescribed symmetry $H$ and the exchange $A$. It uses the inverse of $A$ twice, so no balancing twist is required. Apply the realization of Theorem 4.1 to $E$. [ExchangeInduction](../../CatLib/FusionCategory/Center/ExchangeInduction.lean) then restricts the comparison to the positive section and forgets the half-braidings to recover the right action. For factorizable categories, `realize_boundary` gives every braided autoequivalence class as the restriction of such a module symmetry, proving surjectivity in Corollary 4.6. [InductionInjectivity](../../CatLib/TensorCategory/Center/InductionInjectivity.lean) proves that equal normalized symmetries imply equivalence of the exact indecomposable modules. For factorizable categories it suffices to compare the two restrictions. [Transport of induced algebras](../../CatLib/TensorCategory/Module/InducedUnitTransport.lean) first recovers the same adjoint algebra for both modules. The [reconstruction argument](../P20180108_Shimizu_ModuleClassFunctions/README.md#application-to-reconstruction) then identifies the module categories via a pair of simple generators. The modules and acting category use a common hom universe.

[ActionConjugation](../../CatLib/TensorCategory/Module/ActionConjugation.lean) proves that a module equivalence conjugates the central actions compatibly with tensor products. [InductionInvariance](../../CatLib/TensorCategory/Center/InductionInvariance.lean) uses this to prove invariance of the normalized symmetry. In [PicardClasses](../../CatLib/TensorCategory/Center/PicardClasses.lean) the quotient identifies two modules precisely when a module equivalence exists. The results `stabilizerEquiv` and `boundaryEquiv` are bijections on this quotient for Theorem 4.3 and the factorizable case of Corollary 4.6 respectively. The positive action below provides the comparison with relative tensor products.

## Positive right translations and the subgroup theorem

For the convention of (44), [PositiveAction](../../CatLib/TensorCategory/Center/PositiveAction.lean) shows that the associated center transport fixes the positive section exactly when the right action agrees with positive induction after reversing tensor order. [PositiveUniqueness](../../CatLib/TensorCategory/Center/PositiveUniqueness.lean) proves that a left module equivalence then suffices to give a bimodule equivalence.

In [PositiveClasses](../../CatLib/TensorCategory/Center/PositiveClasses.lean), `positiveIso` identifies the Picard group with the positive stabilizer. The map `inclusion` equips each module with the positive right action and embeds its class into the Brauer–Picard group. The range is precisely the preimage of the stabilizer. The group law on Picard classes is transported along the bijection, and `mul_of_product` proves agreement with any relative tensor product of the associated bimodules. In the factorizable case `positiveBoundaryIso` gives Corollary 4.6 as an isomorphism of groups.

[PositiveBoundary](../../CatLib/TensorCategory/Center/PositiveBoundary.lean) shows that with a balancing twist this boundary equals the earlier boundary defined via negative induction. [The action on classes](../../CatLib/TensorCategory/Center/PositiveActionOnClasses.lean) is equivariant in general. The Peiffer identity reduces to commutation of the two stabilizers.

## Theorem 3.10 and the operations on representatives

[Restriction of central actions](../../CatLib/TensorCategory/Center/RestrictedCentralAction.lean) compares the two module duals under a change of acting category. [Lemma 4.7](../../CatLib/TensorCategory/Center/PicardModuleAction.lean) then identifies conjugation by the induced center symmetry of $g$ with the class of the module on which $X$ acts by $g^{-1}(X)$. The proof constructs this exact indecomposable module and checks the induction equivalence.

[Lemma 4.4 and formula (23)](../../CatLib/TensorCategory/Center/NormalizedInduction.lean) require specifying the tensorators of the two functors in (22). In CatLib’s order of composition, take negative induction from the negative section. For positive induction use the same endofunctors and module constraints as usual, with tensorator given by inverse action associativity followed by the double braiding acting on the module object. This tensorator comes from [forgetting the right action](../../CatLib/TensorCategory/Center/PositiveForget.lean) on the negative section. With these conventions (23) characterizes exactly the restriction boundary. The proof also checks (36) and the Peiffer identity on the twisted representatives.

There is a precise test for omitting the double braiding. For a representative of the restriction boundary, `uncorrected_iff` proves that the two induction functors with the unmodified tensorators satisfy (23) up to monoidal isomorphism **if and only if** the category admits a balancing twist.

## Corollaries 4.8–4.9 and the Peiffer identity

[PicardCrossedModule](../../CatLib/TensorCategory/Center/PicardCrossedModule.lean) proves that the two stabilizers centralize one another for every braided finite tensor category over an algebraically closed field. This proves the Peiffer identity and gives an isomorphism of crossed modules from the Picard classes with the positive right action to the positive stabilizer with restriction to the negative section. Both use the action in (59) and the same base group of braided autoequivalences. Neither factorizability nor a balancing twist is required.

For the commutation argument, let $H$ be the center equivalence of a Picard module $M$ and let $K$ be trivialized on the negative section $N$.

1. [Monodromy](../../CatLib/TensorCategory/Center/TransportMonodromy.lean) detects when a map $Z ⊙ m → W ⊙ n$ comes from a morphism $Z → W ⊗ N([m,n])$ in the center. Applying $K$ to this morphism and using its trivialization gives a map $KZ ⊙ m → KW ⊙ n$. [Uniqueness](../../CatLib/TensorCategory/Center/TransportRelation.lean) makes the construction independent of the chosen coefficient object.
2. [ComparisonIsomorphism](../../CatLib/TensorCategory/Center/ComparisonIsomorphism.lean) expresses the monoidal comparison between the central action and positive induction in terms of maps on $M$. Agreement on positive objects implies [monodromy compatibility](../../CatLib/TensorCategory/Center/ComparisonMonodromy.lean). The [transported maps](../../CatLib/TensorCategory/Center/SectionComparison.lean) preserve the module and tensor equations.
3. In the [comparison square](../../CatLib/TensorCategory/Center/TransportSquare.lean), transporting by $K$ and precomposing by $K$ give the same source. The two targets involve $KH$ and $HK$. Cancelling the dual equivalence and recovering the half-braidings gives a monoidal isomorphism $KH ≅ HK$. Theorem 4.3 then accounts for every class in the positive stabilizer.

## Restriction and conjugation

[NegativeRestriction](../../CatLib/FusionCategory/Center/NegativeRestriction.lean) and [RestrictionHom](../../CatLib/FusionCategory/Center/RestrictionHom.lean) construct the homomorphism $Σ$ in (57) for linear braided monoidal categories. A symmetry that is tensor-trivializable on the positive section preserves the negative section because the two centralize one another. Its restriction is uniquely determined up to monoidal natural isomorphism. The kernel consists of the classes trivializable on both sections. Every element of the image is tensor-trivializable on the Müger center.

[BraidedInduction](../../CatLib/FusionCategory/Center/BraidedInduction.lean) and [RestrictionAction](../../CatLib/FusionCategory/Center/RestrictionAction.lean) prove that (59) defines an action and that $Σ$ is equivariant. These results work over a field without a finiteness or semisimplicity assumption.

[FactorizableRestriction](../../CatLib/FusionCategory/Center/FactorizableRestriction.lean) proves the autoequivalence statement used in Corollary 4.6 and the crossed module in Corollary 4.8 for **factorizable braided multitensor categories**. The hypothesis is that the canonical functor from the Deligne product to the center is an equivalence. To prove injectivity, [PairSections](../../CatLib/CategoryTheory/Monoidal/PairSections.lean) combines the two trivializations and [DeligneReflection](../../CatLib/CategoryTheory/Monoidal/DeligneReflection.lean) extends the resulting monoidal comparison from exterior pairs. For surjectivity, [DeligneSymmetry](../../CatLib/TensorCategory/DeligneSymmetry.lean) changes the second factor by the prescribed autoequivalence. The two unit sections recover the required restrictions. Injectivity then gives the Peiffer identity from equivariance.

## The categorical boundary in the pointed case

Let $C$ be a braided category of finite-dimensional graded spaces defined by an abelian three-cocycle over an algebraically closed field of characteristic zero. The two groups in [PointedCrossedModule](../../CatLib/Models/GradedVec/Twist/PointedCrossedModule.lean) are the group of linear braided autoequivalences of $C$ and the subgroup of linear braided autoequivalences of its Drinfeld center that are tensor-trivializable on the positive copy. Both groups use monoidal natural isomorphism classes.

* [PicardDouble](../../CatLib/Models/GradedVec/Twist/PicardDouble.lean) and [MarkedDouble](../../CatLib/Models/GradedVec/Twist/MarkedDouble.lean) prove Proposition 5.8. The graded presentation of the center remembers the representative of every simple object. The proof identifies both canonical embeddings on homogeneous lines.
* [MarkedBraiding](../../CatLib/Models/GradedVec/Twist/MarkedBraiding.lean) computes the group of braided autoequivalences with prescribed labels. [PicardStabilizer](../../CatLib/Models/GradedVec/Twist/PicardStabilizer.lean) proves Proposition 5.12. Triviality on positive labels gives an actual monoidal natural isomorphism on the entire positive section.
* For Corollary 4.8, the action is conjugation by the induced center equivalence (59). [BraidedInduction](../../CatLib/FusionCategory/Center/BraidedInduction.lean) checks the comparison on the positive embedding. The boundary is restriction to the negative section (57), verified by a monoidal natural isomorphism of the two functors. This realizes the crossed module below on the categorical groups of autoequivalences.

## The orthogonal model

[CrossedModule](../../CatLib/GroupTheory/CrossedModule.lean) records the two identities in Definition 3.8 and deduces centrality of the kernel and normality of the image. The following results concern the pointed model from §5. Write $G$ for the finite abelian group of labels, $q$ for the quadratic form and $b$ for its polarization.

* [PointedPicard](../../CatLib/GroupTheory/PointedPicard.lean) proves Proposition 5.11 and the law of Proposition 5.12. The group is the pointwise stabilizer of $G$ in the orthogonal group of $G×G^*$ with form $Q(x,χ)=χ(x)q(x)$. Its elements correspond bijectively to homomorphisms $f:G^*→G$ satisfying $χ(fχ)=q(fχ)$. Polarizing this equality proves condition (i) automatically for finite $G^*$.
* [PicardBoundary](../../CatLib/GroupTheory/PicardBoundary.lean) computes the inverse by transposition and restricts the stabilizer to the negative copy $x↦(x,b(x)^{-1})$. [PicardAction](../../CatLib/GroupTheory/PicardAction.lean) verifies conjugation, equivariance and the Peiffer identity directly, giving §5.4 including degenerate forms.
* [PicardSubgroup](../../CatLib/GroupTheory/PicardSubgroup.lean) proves Proposition 5.17 over algebraically closed fields of characteristic zero. For every subgroup, induction is injective with image exactly those shifts landing in the subgroup. For the radical, this is exactly the kernel of the boundary.
* [PicardPairs](../../CatLib/GroupTheory/PicardPairs.lean) proves formula (84) and the bijection with subgroups equipped with a perfect bicharacter of diagonal $q$. The boundary is an isomorphism in the nondegenerate case, Example 5.16(i).

## Symmetric categories

In [Example 5.16(iii)](https://msp.org/ant/2013/7-6/ant-v7-n6-p04-p.pdf#page=36) the two cases are interchanged. For a symmetric category the quadratic form is a character $ε$ of order dividing two. [SymmetricPicard](../../CatLib/GroupTheory/SymmetricPicard.lean) proves the following formulas over an algebraically closed field of characteristic zero.

* If $ε$ is a square in $G^*$, the group is $H^2(G^*,k^×)$. This includes the Tannakian case of Example 5.16(ii).
* If $ε$ is not a square, the group is $H^2(G^*,k^×)×C_2$. For $ε$ of order two this is exactly when it generates a direct summand. A parity character detects $ε$ and gives a retraction onto its subgroup.

By double duality, shifts become bicharacters $B$ on $G^*$ satisfying $B(x,x)=B(x,ε)$. The extra sign is $B(ε,ε)$. [CharacteristicPairing](../../CatLib/GroupTheory/CharacteristicPairing.lean) proves that the kernel is isomorphic to the group of alternating bicharacters, using [simultaneous lifts of sign characters](../../CatLib/GroupTheory/SignDiagonal.lean) on the quotient by $ε$. [AlternatingH2](../../CatLib/GroupTheory/AlternatingH2.lean) identifies this group with Mathlib cohomology. [CharacteristicSplit](../../CatLib/GroupTheory/CharacteristicSplit.lean) splits off a sign exactly in the second case. The theorem `symmetric_iff` also checks that the two alternatives have different orders.

## Testing Proposition 5.18

[Cokernel.lean](Cokernel.lean) proves a **counterexample in the pointed crossed module of §5.4** to [Proposition 5.18, equation (88)](https://msp.org/ant/2013/7-6/ant-v7-n6-p04-p.pdf#page=38). Work over any algebraically closed field of characteristic zero. Take $G=C_3×C_3$, a self-duality $D$ of $C_3$, and $q(x,y)=D(x)(x)$. The radical $R$ is the second factor and $q$ is trivial there. The group $\mathrm{Hom}(G/R,R)$ is nontrivial, witnessed by $(x,y)↦(0,x)$. Yet the kernel of the restriction from the cokernel to $\mathrm{Aut}(R)$ is trivial.

The issue is the inference from $f b(G)⊆R$ to $f(G^*)⊆R$ near the end of the proof. For instance, with additive coordinates and $q(x,y)=ζ^{x^2}$ for a primitive cube root $ζ$, take $f(u,v)=(v,v-u)$. Then $(u,v)$ evaluates on $f(u,v)$ with exponent $v^2$, so the shift is admissible. Its boundary sends $(x,y)$ to $(x,y+2x)$. This fixes the quotient, even though the image of $f$ contains $(1,1)$.

[PicardSplitImage](../../CatLib/GroupTheory/PicardSplitImage.lean) and [PicardCokernel](../../CatLib/GroupTheory/PicardCokernel.lean) prove a replacement result. If $q$ is pulled back along a split surjection onto an odd-order metric group, the boundary image consists of **all** isometries fixing the kernel pointwise. First lift the isometry on the quotient through a section. The remaining shear is a product of two lifts of inversion through different sections. Hence the cokernel acts faithfully on the radical.

## Module classes and the boundary

[ModuleBicharacter](../../CatLib/FusionCategory/Pointed/ModuleBicharacter.lean) proves Proposition 5.1, Corollary 5.2 and (68). With forward associators, the multiplication $ψ$ is inverse to the cochain in (63). The pairing is $β(x,y)=c(x,y)ψ(y,x)/ψ(x,y)$. The map from module classes to pairs is a bijection. The proof uses twisted conjugacy and the abelian third cohomology classification.

[CentralLineMap](../../CatLib/FusionCategory/Pointed/CentralLineMap.lean) and [ActionKernel](../../CatLib/FusionCategory/Pointed/ActionKernel.lean) determine which central lines act as the identity on the module. By representability it suffices to test a central map to the subgroup algebra. [InvertibleModule](../../CatLib/FusionCategory/Pointed/InvertibleModule.lean) uses this test for both induction functors. Each is an equivalence exactly when $β$ is perfect (Proposition 5.5). [PicardClasses](../../CatLib/FusionCategory/Pointed/PicardClasses.lean) thus gives a bijection from the module classes satisfying the two induction tests to the stabilizer of the positive section, as in Theorem 4.3.

[InductionBoundary](../../CatLib/FusionCategory/Pointed/InductionBoundary.lean) proves that $α^+(x)$ and $α^-(y)$ are isomorphic module endofunctors exactly when $y=∂(M)(x)$. For uniqueness one needs the condition in **Remark 5.7**, tested on every $x$ in the ambient group. [BoundaryUniqueness](BoundaryUniqueness.lean) checks that the three conditions in [Corollary 5.6](https://msp.org/ant/2013/7-6/ant-v7-n6-p04-p.pdf#page=31) alone admit two solutions on the hyperbolic plane over $C_2$. Take the diagonal subgroup. Both the identity and coordinate swap fix it pointwise and act trivially on the quotient. The full boundary formula selects the swap.

## The monoidal comparison in (23)

[InductionComparison](../../CatLib/FusionCategory/Center/InductionComparison.lean) proves that when the two inductions are equivalences, the comparison is braided. The proof uses naturality of the half-braidings and mutual centralization of the positive and negative sections. [InductionBoundary](../../CatLib/TensorCategory/Module/InductionBoundary.lean) applies this to module categories without any pointedness assumption. It constructs a linear braided autoequivalence $T$, unique up to monoidal natural isomorphism, satisfying $α^+ ≅ α^- ∘ T$ as tensor functors.

[MonoidalBoundary](../../CatLib/FusionCategory/Pointed/MonoidalBoundary.lean) identifies this class for every invertible subgroup model. Theorem `monoidal_boundary_iff` computes the orthogonal transformation from the pairing. Theorem `induction_restriction` identifies it with restriction to the negative section under the stabilizer bijection. Both results concern all objects and include the tensor constraints.

## The center symmetry associated to a module

[ExchangeSections](../../CatLib/FusionCategory/Center/ExchangeSections.lean) constructs a braiding-reversing equivalence $E$ of the center by reversing half-braidings and restoring the tensor order. Write $J$ for the action of the center on the module, valued in the center of the module dual, and $K$ for negative induction. The symmetry $H$ is characterized up to monoidal isomorphism by

$Z(K) ∘ H ≅ J ∘ E.$

[BraidedSection](../../CatLib/FusionCategory/Center/BraidedSection.lean) and [InductionSymmetry](../../CatLib/FusionCategory/Center/InductionSymmetry.lean) show that $H$ is trivializable on the positive section. [The module version](../../CatLib/TensorCategory/Module/InductionSymmetry.lean) proves that for a linear module category over a finite braided tensor category, either induction test implies the other. With a balancing twist, $E$ exchanges the sections monoidally in both directions, and restriction of $H$ satisfies (23). The twist enters the comparison of tensor constraints on the negative section.

In the pointed model [ExchangeLines](../../CatLib/Models/GradedVec/Twist/ExchangeLines.lean) computes $E(1,χ) ≅ (1,χ^{-1})$. [InductionStabilizer](../../CatLib/FusionCategory/Pointed/InductionStabilizer.lean) computes the shift of $H$ on all characters via the kernel of the action. This determines the entire center symmetry, even when restriction to the negative section has a kernel. The result identifies the constructed class with the stabilizer bijection for every invertible subgroup model.

## Relative products and the image criterion

Here $C$ is a balanced braided fusion category over an algebraically closed field of characteristic zero. An invertible bimodule is [one-sided](../../CatLib/FusionCategory/Morita/OneSidedTransport.lean) when its right action on the left module is monoidally isomorphic to negative induction from the tensor reverse. Write $F_M$ for CatLib’s transport of central objects from left to right. The proof compares the two central translation actions to give $H_M ≅ E ∘ F_M ∘ E$.

[OneSidedCriterion](../../CatLib/FusionCategory/Morita/OneSidedCriterion.lean) gives the image test of Theorem 4.3 in these conventions. The bimodule is one-sided if and only if $F_M$ is trivializable on the **negative** section. The exchange changes this into the positive stabilizer for $H_M$. The reverse implication reconstructs the right action by forgetting the center comparison.

[ExchangeSquare](../../CatLib/FusionCategory/Center/ExchangeSquare.lean) proves $E^2 ≅ 1$ monoidally. [OneSidedMultiplication](../../CatLib/FusionCategory/Morita/OneSidedMultiplication.lean) and [OneSidedClasses](../../CatLib/FusionCategory/Morita/OneSidedClasses.lean) give closure, independence of representatives, the regular unit and the product law for any relative product $P ≃ M ⊠_C N$ of invertible bimodules. In the left-to-right convention these identities read $H_P = H_N H_M$ and $Σ(H_P) = Σ(H_N) Σ(H_M)$. The order follows the direction of transport.

For the presentation by bimodules with explicit inverses, the product theorem assumes a relative product. Constructing these products and inverses for all the exact Morita representatives above remains open.
