# Third Cohomology and Fusion Categories

Alexei Davydov and Darren Simmons · [preprint](https://arxiv.org/abs/1704.02401v2) · [Lean reader](Main.lean) · [axiom checks](../../Tests/ThirdCohomology.lean)

## Pointed centers and alternation

* Proposition 2.2.1 and (7). [CentralLines](../../CatLib/Models/GradedVec/Twist/CentralLines.lean) identifies the units of the skeleton of the Drinfeld center with central degrees carrying one-dimensional projective characters. The proof computes the extra factor in multiplication on pure tensors. It works over any field and uses CatLib’s right transport convention.
* Remark 2.2.2 and Corollary 2.2.3. [PointedCenter](../../CatLib/Models/GradedVec/Twist/PointedCenter.lean) divides by the unit object's scalar to identify the kernel even for unnormalized twists. The product of the size of the commutator subgroup and the index of the image of the degree map measures the deficit in the number of invertibles. For finite G over an algebraically closed field of characteristic zero, the center is pointed exactly when G is abelian and the twist is soft.
* Lemma 2.2.4. [ThirdAlternation](../../CatLib/GroupTheory/ThirdAlternation.lean) and [SoftCohomology](../../CatLib/GroupTheory/SoftCohomology.lean) define the six-term alternation homomorphism on Mathlib’s H³ with trivial coefficients. A symmetric multiplier splits for divisible coefficients, identifying the kernel.
* Theorem 2.2.5. [AlternationSurjective](../../CatLib/GroupTheory/AlternationSurjective.lean) lifts every alternating tricharacter of a finite abelian group, even for arbitrary abelian coefficients. The proof uses cyclic factors and the commutator lemma with values in a character group. The quotient isomorphism and the pointed-center criterion give the short exact sequence in the presentation by H³ classes of twists.

The identification of the categorical group of marked modular extensions with this H³ presentation is an external input in the paper. The Lagrangian extension classification, the comparison with ordinary extensions and the quotient associator formula remain open.
