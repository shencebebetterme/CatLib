# Group-theoretical properties of nilpotent modular categories

Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik, [arXiv:0704.0195v2](https://arxiv.org/abs/0704.0195v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/NilpotentModular.lean)

## Group-theoretical criteria

[Corollary 4.14](../../CatLib/FusionCategory/Witt/GroupTheoreticalCriterion.lean) holds for nondegenerate braided fusion categories over an algebraically closed field of characteristic zero. Given a self-centralizing S in the center, [project the simple pairs](../../CatLib/FusionCategory/Witt/CenterProjection.lean) onto the first coordinate to get A. Its centralizer K consists of those X whose positive lifts belong to S. Thus K lies in A. For each pair (X,Y) in S, its product with its dual contains every (Z,1) for Z a constituent of X ⊗ X*. Thus the adjoint of A lies in K. Double centralization gives K′ = A. The reverse implication uses CatLib’s diagonal construction.

* Proposition 6.1 holds in the braided nilpotent case. For any maximal symmetric K, [the adjoint of its centralizer](../../CatLib/FusionCategory/Grading/MaximalSymmetric.lean) lies in K. This yields [a faithful abelian grading](../../CatLib/FusionCategory/Grading/MaximalSymmetricGrading.lean) of the centralizer with neutral component K.
* For Corollary 6.2 and the first assertion of Theorem 6.10, CatLib's [diagonal construction](../../CatLib/FusionCategory/Witt/IntegralBraided.lean) proves that every integral nilpotent braided fusion category is group-theoretical.
* [Theorem 1.5 and Corollaries 6.7–6.8](../../CatLib/FusionCategory/Witt/IntegralPrimePower.lean) apply the braided result to the Drinfeld center and descend along its dominant forgetful functor. The prime-power specialization is available over an algebraically closed field of characteristic zero with small hom spaces, and over ℂ in arbitrary hom universes.

## Sylow decomposition

For Theorems 1.1, 6.10 and 6.12 consider more generally a Hall factor, meaning a fusion subcategory whose FP dimension is coprime to its index. The following arguments use [integer orders](../../CatLib/FusionCategory/Grading/NilpotentMass.lean) in a nilpotent ambient category.

* [Coprime orders imply mutual centralization](../../CatLib/FusionCategory/Grading/CoprimeCentralizer.lean). The proof combines the dimension of a join, the full Müger centralizer formula and divisibility for nested subcategories.
* [Uniqueness](../../CatLib/FusionCategory/Grading/HallSubcategory.lean) follows because any subcategory of order coprime to the index of S lies inside S. Given complementary orders, multiplication gives an exact factorization and a [braided Deligne product equivalence](../../CatLib/FusionCategory/Deligne/BraidedFactorization.lean). This proof avoids applying (24) to arbitrary objects. For instance, a direct sum of the unit with an object outside the factor passes its tensor-power test.
* [Nilpotence passes to subcategories](../../CatLib/FusionCategory/Grading/NilpotentSubcategory.lean). The abelian universal grading of every nontrivial stage admits a prime cyclic quotient. Assuming existence in proper subcategories, the [induction step](../../CatLib/FusionCategory/Grading/HallReduction.lean) reduces existence to complements for Hall factors contained in the Müger center.

### Prime order in the induction step

For a transparent pointed Hall factor Q of prime order q, [the complement](../../CatLib/FusionCategory/Grading/TransparentStabilizer.lean) comes from a quotient of the universal grading. Suppose instead that q does not divide its order. Then Q lies in the adjoint subcategory. By induction that proper subcategory splits as P and Q.

Tensor translation by an element of Q has [period dividing the order of P](../../CatLib/FusionCategory/Grading/OrbitPeriod.lean) whenever it preserves a P-orbit. Coprimality then forces [pointwise fixation](../../CatLib/FusionCategory/Grading/CoprimeTranslation.lean). Some nonunit of Q must [fix an entire component](../../CatLib/FusionCategory/Grading/FixedComponent.lean), since otherwise every simple times its dual would lie in P. The stabilizer contains Q and its simple objects have Drinfeld dimension one. The regular algebra of Q then gives a [prime-index free-module functor](../../CatLib/FusionCategory/Grading/StabilizerIndex.lean). Its [isotypic return](../../CatLib/FusionCategory/Dimension/IsotypicIndex.lean) implies q² divides each fixed simple’s squared FP dimension. This is impossible because a component has the dimension of the adjoint subcategory, divisible by q only once.

### Composite order and conclusion

A [transparent factor of composite order](../../CatLib/FusionCategory/Grading/TransparentRepresentation.lean) contains a proper nontrivial Tannakian subcategory. This follows by taking the even part of the sign grading in the symmetric case or by passing to a prime-index subcategory if all objects are even. Remove this subcategory by de-equivariantization. In the smaller category the required Hall factor is [invariant under the group action](../../CatLib/FusionCategory/Grading/HallTransport.lean) by uniqueness. [Lifting it back](../../CatLib/FusionCategory/Grading/HallDeequivariantization.lean) multiplies the dimension by the group order, using [Galindo–Jones](../P20220112_Galindo_Jones_EquivariantSubcategories/README.md). The lift is still proper, so a second application of induction inside it proves [Hall existence](../../CatLib/FusionCategory/Grading/HallExistence.lean).

[The Sylow factors](../../CatLib/FusionCategory/Grading/Sylow.lean) have the full prime-power orders in the ambient dimension. Each contains every subcategory of order a power of that prime. Their join is the whole category, and each factor gives an exact braided factorization with the join of all the other factors. The explicit Deligne equivalence uses CatLib’s matrix model with ground field and morphisms in universe u and objects in universe u+1. For primes absent from the dimension the factor is trivial.

[Corollary 6.13](../../CatLib/FusionCategory/Grading/NilpotentDimensions.lean) is checked for an algebraically closed characteristic-zero field in Type with small morphisms and objects in Type 1. The odd factor is integral. In the 2-factor the square of a simple dimension divides the square of the global dimension by [ribbon divisibility](../../CatLib/FusionCategory/Dimension/WeakSimpleDivisibility.lean), so each simple dimension lies in ℕ or √2 ℕ.

## The pointed complement and the prime-power criterion

[Theorem 1.2](../../CatLib/FusionCategory/Witt/NilpotentDouble.lean) holds over an algebraically closed field of characteristic zero, using the same universe convention as the Deligne equivalence. The complement is the reverse of a completely anisotropic pointed representative of the Witt class. The product is a center. Integrality descends to its underlying fusion category, which has a pointed Morita partner by the nilpotent-center criterion. The witness includes a normalized cocycle and a linear braided equivalence with the center of Vec_G^ω. No preservation of a chosen twist is required.

The key [nilpotence test](../../CatLib/Models/GradedVec/Twist/NilpotentCenter.lean) works for every twist. Rep(G) embeds in the center of Vec_G^ω and equals its own centralizer. A [self-centralizing subcategory](../../CatLib/FusionCategory/Grading/NilpotentCentralizer.lean) of class n bounds the ambient class by 2n. Moving an adjoint step from one side of a centralizer inclusion to the other uses symmetry of projective centralization. Conversely, nilpotence restricts along full tensor embeddings.

[Theorem 1.3](../../CatLib/FusionCategory/Witt/PrimePowerDoubleTransfer.lean) holds over any algebraically closed field k of characteristic zero in Type, with small Hom spaces and objects in Type 1. The fixed-order version gives |G| = pⁿ from FPdim = p²ⁿ. The existential version includes the trivial group. For an integral category the proof supplies a ribbon whose simple dimensions are the natural numbers specified by FPdim. As in [§2.6, formula (11)](https://arxiv.org/pdf/0704.0195v2#page=7), charge one then means τ⁺ = pⁿ in k.

A [common braided form](../../CatLib/FusionCategory/Finiteness/CommonBraidedForm.lean) compares k with a complex realization. The [Gauss sum](../../CatLib/FusionCategory/Dimension/GaussTransfer.lean) agrees term by term because the twist is the ratio of the simple dimension to the Drinfeld dimension. The [Lagrangian comparison](../../CatLib/FusionCategory/Witt/LagrangianTransfer.lean) transports the Tannakian simple labels and their dimension square. This recovers a normalized twisted double of the same order over k, without requiring an embedding of k into ℂ.

The [complex argument](../../CatLib/FusionCategory/Witt/PrimePowerDouble.lean) has three steps.

1. Under [integral condensation](../../CatLib/FusionCategory/Witt/ReductionOrder.lean), FPdim drops by an integer square. The anisotropic representative therefore still has dimension a square power of p. It is pointed and retains central charge one.
2. The [quadratic form on the simple labels](../../CatLib/FusionCategory/Witt/AnisotropicTwists.lean) makes all twists roots of unity of p-power order. Removing the tensor unit from the Gauss sum leaves a positive integer unless the category is trivial. By [averaging over coprime powers](../../CatLib/NumberTheory/PrimePowerRootSum.lean), one remaining twist must be 1.
3. Such an invertible would be a nontrivial object in a [Tannakian subcategory](../../CatLib/FusionCategory/Grading/EvenSimple.lean), contradicting complete anisotropy. Thus the Witt class vanishes and the nilpotent-center criterion supplies the group and cocycle.
