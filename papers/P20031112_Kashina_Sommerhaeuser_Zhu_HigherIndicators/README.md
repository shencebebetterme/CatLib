# On Higher Frobenius-Schur Indicators

Yevgenia Kashina, Yorck Sommerhäuser and Yongchang Zhu,
[arXiv:math/0311199v2](https://arxiv.org/abs/math/0311199v2).
[Lean reader](Main.lean) · [Axiom audit](../../Tests/HigherIndicators.lean) · [Library](../../CatLib/HopfAlgebra/HigherIndicators/)

Let H be a finite-dimensional semisimple Hopf algebra in characteristic zero
and V a finite-dimensional module. The m-th indicator evaluates the
character of V on the m-th Sweedler power of a normalized integral.
The spectral and character-field results use an algebraically closed field.
The prime divisor theorem holds over any characteristic-zero field.

## Permutations and windings

For §§1.2–1.3, [iterated coproducts](../../CatLib/HopfAlgebra/HigherIndicators/Coproduct.lean)
are convolution products of the individual tensor inclusions. Their algebra
maps work over a commutative semiring. With zero-based indices the
[permutation product](../../CatLib/HopfAlgebra/HigherIndicators/PermutationMonoid.lean)
sends in+j to σ(j)m+τ(i) for σ of degree n and τ of degree m.
[Iteration](../../CatLib/HopfAlgebra/HigherIndicators/PermutationPower.lean)
makes Sweedler powers a right action of this monoid, including degree zero.

For §§1.4–1.6, [normalization](../../CatLib/HopfAlgebra/HigherIndicators/PowerSequence.lean)
retracts the monoid of finite positive sequences onto its submonoid of
divisibility chains. Each adjacent pair of a running gcd and the next
entry gives a radix and a coprime multiplier after dividing by the new
gcd. The [permutation homomorphism](../../CatLib/HopfAlgebra/HigherIndicators/SequencePermutation.lean)
combines these digits using the block product. Its action recovers
ordinary powers for singletons and winding powers for coprime pairs.

For §2.1, [cyclic symmetry](../../CatLib/HopfAlgebra/HigherIndicators/CyclicCoproduct.lean)
and [two integral identities](../../CatLib/HopfAlgebra/HigherIndicators/IntegralSlide.lean)
give [centrality](../../CatLib/HopfAlgebra/HigherIndicators/WindingCentral.lean)
of every coprime winding power of the integral, including the ordinary
powers, over any characteristic-zero field.

Section 2.2 concerns arbitrary cocommutative inputs. The
[column formula](../../CatLib/HopfAlgebra/HigherIndicators/PowerCoproduct.lean)
computes the coproduct of an arbitrary permutation power. For coprime
windings, [the two contractions](../../CatLib/HopfAlgebra/HigherIndicators/WindingContraction.lean)
against a cocommutative functional agree. The proof also works over a
commutative semiring for a functional satisfying f(ab) = f(ba).
This result does not assert cocommutativity of the winding power.

In [§2.3](../../CatLib/HopfAlgebra/HigherIndicators/Winding.lean),
`trace_winding` evaluates the trace of the diagonal action followed by
r rotations at **every** element of H. The answer is the character on
the Sweedler power ordered by multiplication by r modulo m, for
gcd(r,m) = 1. At the integral, `first_winding` identifies this value with
the trace on invariants, and `galois_winding` gives the first Galois law
in this notation. The identity permutation recovers `HopfIndicator.power`.

## Three trace formulas

1. **§2.3.** [Tensor coordinates](../../CatLib/HopfAlgebra/HigherIndicators/Coefficients.lean)
   use words of length m in a basis of V. Averaging by the integral
   projects onto the [invariant tensors](../../CatLib/HopfAlgebra/HigherIndicators/Invariants.lean).
   For positive m, cyclic rotation preserves this subspace, has m-th
   power the identity and has trace equal to the indicator.
2. **§§3.1–3.2.** The [canonical tensor](../../CatLib/HopfAlgebra/HigherIndicators/Canonical.lean)
   acts on V ⊗ H*. Its order equals the module exponent by the Sweedler
   power test. Its m-th power has trace dim(H) times the indicator.
3. **§6.4.** The same operator is the Drinfeld element acting on the
   [induced module](../../CatLib/HopfAlgebra/HigherIndicators/Induction.lean)
   of the double. The proof gives the [universal mapping property](../../CatLib/HopfAlgebra/HigherIndicators/InductionProperty.lean)
   and computes the [induced character](../../CatLib/HopfAlgebra/HigherIndicators/InducedCharacter.lean)
   on arbitrary elements by adjoint averaging.

## Consequences

- [Arithmetic](../../CatLib/HopfAlgebra/HigherIndicators/Arithmetic.lean)
  proves periodicity, the two Galois actions and integrality when m is
  coprime to d/gcd(d,m), where d is the module exponent. This includes
  square-free d. [Cauchy](../../CatLib/HopfAlgebra/HigherIndicators/Cauchy.lean)
  gives identical prime divisors for dim(H) and exp(H).
- **§§4–5.** If n is the first positive degree with invariant tensors
  and r their dimension, then n ≤ dim(H) and n divides dim(H)·r.
  [Order](../../CatLib/HopfAlgebra/HigherIndicators/Order.lean) also
  bounds n by d. [Character degree](../../CatLib/HopfAlgebra/HigherIndicators/CharacterDegree.lean)
  bounds n by the degree of the minimal polynomial of the character.
- **§§5.1–5.2.** The [joint annihilator](../../CatLib/HopfAlgebra/HigherIndicators/Annihilator.lean)
  of all tensor powers, including degree zero, is the largest two-sided
  Hopf ideal annihilating V. A simple appears in a tensor power exactly
  when this ideal kills it. [The character matrix](../../CatLib/HopfAlgebra/HigherIndicators/Indecomposable.lean)
  is indecomposable exactly when the ideal is zero. Here indecomposability
  excludes a proper nonempty set of columns supported on the corresponding
  rows. This includes the one-by-one zero matrix. For nonzero V the criterion
  is also equivalent to irreducibility and to reaching every simple in a
  positive degree at most the number of simples. The order satisfies the
  same bound even without the generation assumption.
  [The block decomposition](../../CatLib/FusionRing/Grading/MatrixComponents.lean)
  works for every nonnegative element of a unital fusion ring.
- **§5.4.** The [spectral index](../../CatLib/FusionRing/Grading/ReturnSpectrum.lean)
  is the gcd of the return degrees for any nonzero positive element of a
  fusion ring. The [Hopf quotient](../../CatLib/HopfAlgebra/HigherIndicators/Generated.lean)
  kills precisely the joint annihilator of all tensor powers. The
  [grouplikes acting by scalars](../../CatLib/HopfAlgebra/HigherIndicators/Index.lean)
  form a central cyclic subgroup of order equal to the index. For simple V
  these are all the central grouplikes. The index [divides both n and d](../../CatLib/HopfAlgebra/HigherIndicators/Returns.lean).
- **§§6.2–6.3.** [Cyclotomic Hopf-link characters](../../CatLib/Modular/PeriodCharacters.lean)
  and [central restriction](../../CatLib/FusionCategory/Center/RationalSurjection.lean)
  give two [finite products of subfields](../../CatLib/HopfAlgebra/HigherIndicators/RationalCenter.lean)
  of the exp(H)-th cyclotomic field, one for the rational character ring
  of the double and one for the center of the rational character ring
  of H. The model uses rationalized Grothendieck rings and the Drinfeld
  center for double modules.

The examples in §§4 and 7 are outside this reader.
