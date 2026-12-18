# On Higher Frobenius-Schur Indicators

Yevgenia Kashina, Yorck Sommerhäuser and Yongchang Zhu,
[arXiv:math/0311199v2](https://arxiv.org/abs/math/0311199v2).
[Lean reader](Main.lean) · [Axiom audit](../../Tests/HigherIndicators.lean) · [Library](../../CatLib/HopfAlgebra/HigherIndicators/)

Let H be a finite-dimensional semisimple Hopf algebra in characteristic zero
and V a finite-dimensional module. The m-th indicator evaluates the
character of V on the m-th Sweedler power of a normalized integral.
The spectral and character-field results use an algebraically closed field.
The prime divisor theorem holds over any characteristic-zero field.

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

The reader treats winding through powers of the rotation operator.
It omits the general permutation calculus for Sweedler powers, the
annihilator criterion for matrix indecomposability and the examples
in §§4 and 7.
