# Braid group representations from twisted quantum doubles of finite groups

Pavel Etingof, Eric Rowell and Sarah Witherspoon · [arXiv:math/0703274v1](https://arxiv.org/abs/math/0703274v1) · [Reader](Main.lean) · [Axiom audit](../../Tests/TwistedBraidImages.lean)

The [braid action](../../CatLib/CategoryTheory/Monoidal/ArtinBraid.lean) is the Artin presentation acting by actual crossings on left-associated tensor powers with an initial tensor unit. The category in the double theorems is the Drinfeld center of the cocycle-twisted category of graded vector spaces. This realizes the twisted double through homogeneous spaces with projective conjugation transport. The reader works directly in this model and does not construct a second category of modules over a quasi-Hopf algebra.

## Results

* **Theorem 4.2** holds for finiteness over any algebraically closed field. [Finiteness.lean](../../CatLib/Models/GradedVec/Twist/Braid/Finiteness.lean) gives the stronger monomial subquotient statement for nontrivial groups and a uniform bound for all groups. The proof uses the degree-three case of Lemma 4.3. The scalar group of roots of unity of order dividing |G| is unchanged when the characteristic factors are removed.
* **Corollary 4.4** follows by [transport along faithful braided functors](../../CatLib/CategoryTheory/Monoidal/BraidImage.lean). A [group-theoretical category](../../CatLib/FusionCategory/Pointed/BraidImage.lean) has a pointed Morita partner, so its center has property F. A braiding embeds the original category into its center.
* **Theorem 4.5** holds in the same twisted center in every characteristic. The [proof for p-groups](../../CatLib/Models/GradedVec/Twist/Braid/Pure.lean) uses induction on the quotient by the center. When a pure braid acts trivially modulo the center, it changes the transport records by central translations. Iteration kills these translations and then the remaining scalar factors by powers of p.

## Why the endpoint permutation matters

The [stronger sentence of Theorem 4.2](https://arxiv.org/pdf/math/0703274v1#page=4) gives the monomial group with m = |G|^(2n) coordinates and r the prime-to-characteristic part of |G|. For G trivial, m = r = 1. Every subquotient of this group is trivial. On the other hand, the positive crossing on two strands labeled by the direct sum of two tensor units exchanges the distinct mixed summands. [Trivial.lean](../../CatLib/Models/GradedVec/Twist/Braid/Trivial.lean) checks this counterexample in characteristic zero. The conclusion about finiteness is unaffected.

The uniform bound uses the product of the endpoint permutation group and the monomial group. The [calculation on spanning tensors](../../CatLib/Models/GradedVec/Twist/Braid/Action.lean) keeps the original vector labels separate from the initial degrees and accumulated transports. The latter two records give exactly m coordinates. If G is nontrivial, an exceptional initial degree marks any selected strand, so the record permutation determines the endpoint permutation. This recovers the stated bound in that case.

The proof bypasses the free-module reduction and the filtration lemma. The higher cohomology generalization of Lemma 4.3 and the closing questions are outside this reader.
