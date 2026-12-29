# On weakly group-theoretical non-degenerate braided fusion categories

Sonia Natale · [arXiv:1301.6078v1](https://arxiv.org/abs/1301.6078v1) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/NataleWeakWitt.lean) · [Super Witt checks](../../Tests/SuperWittHom.lean)

## Witt classes

[Theorem 5.3 and Lemma 6.1](../../CatLib/FusionCategory/Witt/WeakReduction.lean) use the [core theorem](../P20170411_Natale_Core/README.md) and track weak group-theoreticity and integrality through condensation. [Theorem 6.2](../../CatLib/FusionCategory/Witt/WeakGeneration.lean) gives a representative of the Witt class over any algebraically closed field of characteristic zero consisting of a pointed category and at most one Ising factor. This splitting uses small fields and Hom spaces with objects in Type 1. In the integral case the class belongs to the pointed subgroup, with the field and Hom spaces in any common universe.

[Corollary 6.3](../../CatLib/Models/WZW/WittGeneration/Forms.lean) holds for CatLib’s WZW quantum models over any algebraically closed field k of characteristic zero in Type. `weak_over` requires only weak group-theoreticality of the given nondegenerate model. The stronger `weak_generated` uses just type A at level one and A₁ at level two. It works for any choice of common models over an algebraically closed field embedded in both k and ℂ. Their Witt classes are independent of the model for fixed embeddings. The [complex proof](../../CatLib/Models/WZW/WittGeneration/Natale.lean) uses the [level-two comparison](../../CatLib/Models/WZW/WittGeneration/LevelTwo.lean) to match the quantum and Racah models by dimension and Gauss sum, giving three times the Ising class. The reader uses the quantum realization of WZW categories. An independent equivalence to affine Lie algebra representations is outside its scope.

[Scalar extension](../../CatLib/FusionCategory/Witt/ScalarExtension/Equivalence.lean) induces an isomorphism of Witt groups. The proof [specializes](../../CatLib/TensorCategory/Module/EtaleDescent.lean) the multiplication, unit and bimodule section of an étale algebra at one point to reflect the existence of Lagrangian algebras. For surjectivity, [algebraic descent](../../CatLib/FusionCategory/Witt/ScalarExtension/Algebraic.lean) gives the tensor structure and braiding over the algebraic numbers, with an actual braided equivalence after extension. [Transport](../../CatLib/FusionCategory/Witt/ScalarExtension/Transport.lean) carries pointed and Ising representatives to representatives of the same dimension and rank.

The proof of [DMNO, Remark 6.5](https://arxiv.org/pdf/1009.2117#page=33) uses [induction on the order of a pointed representative](../../CatLib/Models/WZW/WittGeneration/Induction.lean). For each odd prime p choose a quadratic nonresidue r between 1 and p. Splitting the level-one model for sl(pr) gives a factor of dimension p. Its self-braidings rule out a braided embedding of the level-one sl(p) model, so the two classes differ. Their difference supplies the nontrivial square-order generator at p. At two, [reduction modulo three](../../CatLib/NumberTheory/TorsionCongruence.lean) bounds the charge of a square-order representative by eighth roots of unity. Even powers of the Ising class supply these phases. The [primary charge test](../../CatLib/FusionCategory/Signature/Pointed/Generation.lean) then gives the required subgroup membership.

[Remark 6.4](../../CatLib/FusionCategory/SuperWitt/WeakPointed.lean) supplies a pointed nondegenerate category whose scalar extension by sVec has the same super-Witt class. In the nonpointed case the completely anisotropic representative has adjoint subcategory equivalent to sVec. Its centralizer is the pointed part. The result uses small fields and Hom spaces over any algebraically closed field of characteristic zero.

[Corollary 6.5](../../CatLib/FusionCategory/Witt/WeakCenter.lean) gives a pointed completely anisotropic B and an integral nilpotent D with a braided equivalence Z(D) ≃ C ⊠ B. The same witness is cyclically nilpotent if C is solvable. The proof chooses B in the inverse Witt class, changes the center presentation by Morita equivalence and proves integrality of the final D via the dominant forgetful functor. The field and Hom spaces can share any universe.

## Solvability

[Theorem 7.2](../../CatLib/FusionCategory/PrimeDegrees/Solvability.lean) passes to the integral adjoint subcategory. It suffices to impose the common prime-power hypothesis on integral simple dimensions. [Corollary 7.3](../../CatLib/FusionCategory/PrimeDegrees/SquareDivisors.lean) and [Theorem 7.4](../../CatLib/FusionCategory/PrimeDegrees/Burnside.lean) use divisibility of simple dimension squares. With two prime powers and a square-free cofactor the proof gives solvability, which also yields Corollary 5.4 of the later core paper.

## The two bounds in §8

The [arithmetic checks](MissingOrders.lean) exhibit omissions in the factorizations used in the proofs of [Theorem 8.1](https://arxiv.org/pdf/1301.6078v1#page=15) and [Theorem 8.2](https://arxiv.org/pdf/1301.6078v1#page=16). In each row the second square also has three distinct repeated prime factors.

| Range | Listed square | Additional square |
| --- | --- | --- |
| Below 1800 | 900 = 30² | 1764 = 42² |
| Odd and below 33075 | 11025 = 105² | 27225 = 165² |

[SmallOrders](../../CatLib/FusionCategory/PrimeDegrees/SmallOrders.lean) proves the exhaustive split by stripping off the largest square divisor. For all four exceptions, the centralizer of the pointed part is analyzed in [ExceptionalCenter](../../CatLib/FusionCategory/PrimeDegrees/ExceptionalCenter.lean). With trivial center the nonunit squares cannot satisfy the [dimension equation](../../CatLib/FusionCategory/PrimeDegrees/Exceptions.lean). With a transparent fermion the free pairing of simples forces a small odd degree. [SmallDimensions](../../CatLib/FusionCategory/PrimeDegrees/SmallDimensions.lean) completes the induction and proves both statements, strengthening the first conclusion to solvability. The order bounds use categories in Type 1 with small Hom spaces over an algebraically closed field of characteristic zero.
