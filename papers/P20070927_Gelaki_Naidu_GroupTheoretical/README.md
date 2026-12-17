# Some properties of group-theoretical categories

Shlomo Gelaki and Deepak Naidu · [preprint](https://arxiv.org/abs/0709.4326) · [Lean reader](Main.lean) · [axiom audit](../../Tests/DoubleCosetGrading.lean)

## Double-coset support

* Lemma 3.6 gives an [order isomorphism](../../CatLib/GroupTheory/DoubleCosetSupport.lean) between closed supports in H ∖ G / H and intermediate subgroups. Only the support of a product is needed. No assertion of associativity of the 0–1 structure constants is used.
* Proposition 3.7 holds [at every stage](../../CatLib/GroupTheory/DoubleCosetSeries.lean). The subgroup at step n + 1 is the normal closure of H in the subgroup at step n. Thus the first trivial stage is the defect of H, and termination is equivalent to subnormality.
* Remark 4.2 gives a [group grading](../../CatLib/FusionRing/Grading/DoubleCosetQuotient.lean) by the quotient by the normal closure of H. Surjectivity passes to this grading.

## Why the two bounds in Proposition 3.5 differ

[Definition 3.3](https://arxiv.org/pdf/0709.4326#page=5) measures products of whole components. The adjoint series uses products of a simple with its own dual. In [Vec over S₃](../../CatLib/Models/GradedVec/DoubleCosets.lean), coarsen the usual grading by the stabilizer of 0. There are [two labels](../../CatLib/GroupTheory/DoubleCosetS3.lean), with the Fibonacci rule x² = 1 + x. Both labels occur in the product of the x component with itself. Each simple line tensored with its dual gives only the unit. Thus the source is nilpotent and the label series never terminates.

The [upper bound](../../CatLib/FusionRing/Grading/DoubleCoset.lean) needs only compatibility. For the lower bound, `FullProducts` requires every simple pair to realize every allowed output degree, with every input degree represented. Under this hypothesis the image agrees with the series at each stage. The [categorical criterion](../../CatLib/FusionCategory/Grading/DoubleCoset.lean) computes the neutral adjoint series inside the ambient category.

## The concrete category C(G,ω,H,ψ)

[Theorem 4.1](../../CatLib/FusionCategory/Pointed/DoubleCosetGrading.lean) uses actual twisted subgroup bimodules over an algebraically closed field of characteristic zero. The [support calculation](../../CatLib/FusionCategory/Pointed/BimoduleSupport.lean) starts with a nonzero vector of degree x in P. It gives a split inclusion of the free right module on the line of degree x. Tensoring over the subgroup algebra with Q exhibits the translate by x of Q as a retract. This proves the full product condition. A simple quotient of the free bimodule on a line is supported on a single double coset.

The neutral simples are precisely those supported on H. The resulting nilpotence criterion requires subnormality and termination of the neutral adjoint series. The equivalence of this neutral category with Rep(H) and the group-only form of Corollary 4.3 remain open.

## Invertibles

For a simple bimodule, [invertibility](../../CatLib/FusionCategory/Pointed/BimoduleInvertible.lean) is equivalent to simplicity as a right module. Equivalently its fibres have rank one throughout a single normalizer coset and vanish elsewhere. The [homomorphism to N_G(H)/H](../../CatLib/FusionCategory/Pointed/NormalizerHom.lean) has kernel exactly the invertibles with nonzero identity fibre. The projective stabilizer correspondence in Theorem 5.1, the character kernel and explicit crossed product in Theorem 5.2, and Section 6 remain open.
