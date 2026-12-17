# The Picard crossed module of a braided tensor category

Alexei Davydov and Dmitri Nikshych · [preprint](https://arxiv.org/abs/1202.0061v1) · [Lean reader](Main.lean) · [axiom checks](../../Tests/PicardCrossedModule.lean)

## The orthogonal model

[CrossedModule](../../CatLib/GroupTheory/CrossedModule.lean) records the two identities in Definition 3.8 and deduces centrality of the kernel and normality of the image. The following results concern the pointed model from §5. Write $G$ for the finite abelian group of labels, $q$ for the quadratic form and $b$ for its polarization.

* [PointedPicard](../../CatLib/GroupTheory/PointedPicard.lean) proves Proposition 5.11 and the law of Proposition 5.12. The group is the pointwise stabilizer of $G$ in the orthogonal group of $G×G^*$ with form $Q(x,χ)=χ(x)q(x)$. Its elements correspond bijectively to homomorphisms $f:G^*→G$ satisfying $χ(fχ)=q(fχ)$. Polarizing this equality proves condition (i) automatically for finite $G^*$.
* [PicardBoundary](../../CatLib/GroupTheory/PicardBoundary.lean) computes the inverse by transposition and restricts the stabilizer to the negative copy $x↦(x,b(x)^{-1})$. [PicardAction](../../CatLib/GroupTheory/PicardAction.lean) verifies conjugation, equivariance and the Peiffer identity directly, giving §5.4 including degenerate forms.
* [PicardSubgroup](../../CatLib/GroupTheory/PicardSubgroup.lean) proves Proposition 5.17 over algebraically closed fields of characteristic zero. For every subgroup, induction is injective with image exactly those shifts landing in the subgroup. For the radical, this is exactly the kernel of the boundary.
* [PicardPairs](../../CatLib/GroupTheory/PicardPairs.lean) proves formula (84) and the bijection with subgroups equipped with a perfect bicharacter of diagonal $q$. The boundary is an isomorphism in the nondegenerate case, Example 5.16(i).

The comparison with module categories, the general finite tensor category theorems and the cokernel computation are open here.
