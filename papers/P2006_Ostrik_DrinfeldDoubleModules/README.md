# Module categories over the Drinfeld double of a finite group

Viktor Ostrik, [arXiv:math/0202130v2](https://arxiv.org/abs/math/0202130v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/TwistedDoubleModules.lean)

Throughout, k is algebraically closed of characteristic zero. The module classes are nonzero indecomposable semisimple module categories up to module equivalence. The field, groups and morphisms lie in universe u and the concrete categories have objects in universe u+1.

## Pointed categories and Morita equivalence

* Example 2.1. A pair consists of a subgroup H and a trivialization of the restricted twist. For each H admitting a trivialization, the choices modulo rescaling form the usual torsor for second cohomology. [Twisted conjugacy](../../CatLib/FusionCategory/Pointed/ModuleConjugacy.lean) tests whether translation by x matches the stabilizers and admits the left subgroup action on the translated right regular module. The lemma `translated_cochain` expresses the latter test using a scalar coboundary. It extracts the translated cochain from internal composition, accounting for the associator. The [bijection](../../CatLib/FusionCategory/Pointed/ModuleParameters.lean) sends the pair to right modules over its twisted subgroup algebra.
* Proposition 2.1 and Corollary 2.2. The [Morita correspondence](../../CatLib/FusionCategory/Finiteness/MoritaParameters.lean) uses the mixed category of module functors. Essential surjectivity supplies a preimage, and postcomposition shows that distinct classes have distinct preimages. Applying the cardinal inequality to the inverse Morita equivalence gives bijectivity by finiteness. We use small models when transporting through a braided equivalence of centers.
* The [parametrization in Theorem 3.1](../../CatLib/FusionCategory/Pointed/GroupTheoreticalModules.lean) follows for actual subgroup bimodule categories. The explicit identification of each transported class with the indicated mixed bimodule model remains open.

## Theorem 3.2

The [twisted-double classification](../../CatLib/FusionCategory/Pointed/TwistedDoubleModules.lean) gives a bijection from twisted conjugacy classes of subgroup data on G × G to equivalence classes of indecomposable module categories over Z(Vec_G^ω). A subgroup is admissible exactly when the class of the ratio of the two pullbacks vanishes on it.

In the second factor of the enveloping category, label each [reversed line](../../CatLib/FusionCategory/Pointed/ReverseVertices.lean) by its inverse degree. Its associator on a triple (a,b,c) is the inverse of ω(c⁻¹,b⁻¹,a⁻¹). A [two-cochain](../../CatLib/GroupTheory/EnvelopingCocycle.lean) changes that associator to the inverse of ω(a,b,c), including the correction for unnormalized cocycles. [Reconstruction with a specified associator](../../CatLib/FusionCategory/Pointed/VertexReconstruction.lean) now gives the [tensor equivalence](../../CatLib/FusionCategory/Pointed/EnvelopingProduct.lean) with graded spaces on G × G, preserving the simple labels.

The rank formulas in Proposition 3.1 and Theorem 3.3 and the fiber functor criteria remain open here.
