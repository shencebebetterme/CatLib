# On the exponent of finite-dimensional Hopf algebras

Pavel Etingof and Shlomo Gelaki, [arXiv:math/9812151v2](https://arxiv.org/abs/math/9812151v2).
[Lean reader](Main.lean) · [Axiom audit](../../Tests/HopfExponent.lean) · [Library](../../CatLib/HopfAlgebra/Exponent/)

## How to read the exponent

For a finite-dimensional Hopf algebra over a field, `HopfExponent.power k H n`
is the twisted Sweedler power of Definition 2.1. The unit in its convolution
algebra is the counit followed by the unit map. As in Lean's `orderOf`,
zero denotes infinite exponent. Thus `dvd_iff` tests the defining identity
even when the exponent is infinite.

| Paper | Result | Proof in CatLib |
| --- | --- | --- |
| Proposition 2.2(1–3, 7–8) | Grouplikes, finite group algebras, multiples, subalgebras, quotients and field extension | [Characters](../../CatLib/HopfAlgebra/Exponent/Characters.lean), [Naturality](../../CatLib/HopfAlgebra/Exponent/Naturality.lean), [Triangular](../../CatLib/HopfAlgebra/Exponent/Triangular.lean) |
| Proposition 2.2(4–6) and Corollary 2.6 | Duality, the tensor lcm, commutativity and cocommutativity at exponent two, and invariance under either opposite | [Properties](../../CatLib/HopfAlgebra/Exponent/Properties.lean) |
| Example 2.4 | Nontrivial skew primitives force infinite exponent in characteristic zero | [Skew primitives](../../CatLib/HopfAlgebra/Exponent/SkewPrimitive.lean) |
| Theorem 2.5 | Equivalence with the R-product, Drinfeld order, monodromy order and every nonzero solution of the coproduct equation | [Drinfeld](../../CatLib/HopfAlgebra/Exponent/Drinfeld.lean), [Canonical](../../CatLib/HopfAlgebra/Exponent/Canonical.lean), [Monodromy](../../CatLib/HopfAlgebra/Exponent/Monodromy.lean) |
| Proposition 3.2 | A quasitriangular Hopf isomorphism D(Hᴶ) ≃ D(H)ᴶ | [Twist comparison](../../CatLib/HopfAlgebra/QuantumDouble/Twist.lean) |
| Theorem 3.3 | Twists preserve the exponent. More generally a tensor equivalence of finite representation categories preserves it. | [Center](../../CatLib/HopfAlgebra/Exponent/Center.lean), [Twist](../../CatLib/HopfAlgebra/Exponent/Twist.lean) |
| Corollary 3.4 | The double has the same ordinary exponent over every field | [Double](../../CatLib/HopfAlgebra/QuasiExponent/Double.lean), [scalar extension](../../CatLib/HopfAlgebra/QuantumDouble/ScalarMonodromy.lean) |
| Theorem 4.2 | For semisimple triangular Hopf algebras in characteristic zero the exponent divides the dimension d. | [Triangular](../../CatLib/HopfAlgebra/Exponent/Triangular.lean) |
| Theorem 4.3 | Under semisimplicity and cosemisimplicity the exponent divides d³ over every field. | [Cubic](../../CatLib/HopfAlgebra/Exponent/Cubic.lean), [Dimension](../../CatLib/HopfAlgebra/Exponent/Dimension.lean) |
| Lemma 4.7 | The canonical tensor and Drinfeld determinant bounds hold for arbitrary finite-dimensional representations. | [Determinants](../../CatLib/HopfAlgebra/Exponent/Determinant/Drinfeld.lean) |
| Theorem 4.8 | Over an algebraically closed field, the orders of the eigenvalues of z and u divide d²N and 2d²N, where N is the gcd of the dimensions of the simples in the block. | [Blocks](../../CatLib/HopfAlgebra/FiniteModuleRep/Block.lean), [Eigenvalues](../../CatLib/HopfAlgebra/Exponent/Eigenvalues.lean) |
| Corollaries 4.9–4.10 | The exponent is finite when u acts semisimply in the regular module or when the field has positive characteristic. | [Unipotence](../../CatLib/HopfAlgebra/Exponent/Unipotence.lean), [Finite order](../../CatLib/HopfAlgebra/Exponent/FiniteOrder.lean) |

The cubic bound uses modularity of the center in characteristic zero and
specializes the ordinary power identity through a Witt lift. For general
Hopf algebras, higher differences of the twisted powers descend a unipotence
identity from the algebraic closure. This last argument needs no lift.

The reader treats finite dimension throughout. At exponent dividing two,
the inverse square of the antipode is the convolution inverse of the
identity. It equals the antipode. Applying this algebra map to the
convolution equation shows that the antipode itself is the identity.

For Example 2.4, normalize the endpoints of a skew primitive x to g and 1.
In the coproduct of its nth twisted power, project the second leg onto
the identity grouplike and reduce the first modulo the span of grouplikes.
The surviving summands each give x. At n = r·ord(g), there are exactly r
of them. For a nontrivial skew primitive, any period must therefore be a
multiple of char(k)·ord(g). This includes infinite exponent over any
characteristic-zero field. For a pointed Hopf algebra the Taft–Wilson
theorem supplies such an element whenever grouplikes fail to span H.

For Proposition 3.2, [push the twist](../../CatLib/HopfAlgebra/Quantum/MapTwist.lean)
along H → D(H). The equivalence of centers identifies the endomorphism
algebras of the two fiber functors. Naturality at the tensorator gives
the conjugated coproduct J⁻¹ΔJ. The braided functor law on the inverse
crossing gives the R-matrix (J₂₁)⁻¹RJ. Both identities hold over every field.

## Questions 5.1 and 5.2

For a semisimple and cosemisimple Hopf algebra over any field, [the
exponent and dimension have the same prime divisors](../../CatLib/HopfAlgebra/Exponent/Cauchy.lean).
In particular one is a power of p exactly when the other is, including
the zeroth power. The characteristic-zero input is the
[Cauchy theorem of Kashina, Sommerhäuser and Zhu](../../CatLib/HopfAlgebra/HigherIndicators/Cauchy.lean).

The step to positive characteristic uses the *exact* exponent of a finite
free Hopf lift. [Period reflection](../../CatLib/HopfAlgebra/Exponent/Reflection.lean)
applies to any finite-order operator T over the local base whose period
N is invertible in the special fiber. If T reduces to the identity, then
1 + T + ⋯ + Tᴺ⁻¹ reduces to N times the identity, hence is invertible.
Multiplication by T − 1 shows T = 1. Apply this to a power of left
convolution by the identity, with N the cube of the dimension. The
dimension is nonzero in the residue field by semisimplicity and
cosemisimplicity. This proves equality of the two exponents before
applying the Cauchy theorem on the generic fiber.

Question 5.3 remains separate.

## Corollary 4.4

For a split Hopf projection A → H, [the antipode on the coinvariants](../../CatLib/HopfAlgebra/Exponent/AntipodeSquare.lean)
has order dividing 2(dim H)³ if A and H are finite dimensional,
semisimple and cosemisimple. In characteristic zero, semisimplicity
suffices and triangular H gives the sharper divisor 2 dim H.

In an involutive ambient Hopf algebra, the square on x is the action of
the coaction coefficient x₋₁ on x₀. [Iteration](../../CatLib/HopfAlgebra/Exponent/Coaction.lean)
takes convolution powers of the identity on H because the braided
antipode is colinear. This gives the intermediate divisor 2 exp H.

Starting from a [braided Hopf algebra V](../../CatLib/HopfAlgebra/YetterDrinfeld/BraidedHopfAlgebra.lean)
over H, CatLib constructs the [bosonization V # H](../../CatLib/HopfAlgebra/Bosonization/Hopf.lean).
The two coalgebra projections recover the tensor coordinates and factor
the identity into two convolution units. Inverting the factors gives the
ordinary antipode. Normalized right integrals prove that
[semisimplicity](../../CatLib/HopfAlgebra/Bosonization/Semisimple.lean)
and [cosemisimplicity](../../CatLib/HopfAlgebra/Bosonization/Cosemisimple.lean)
each pass from the two factors to V # H.

[The resulting bounds](../../CatLib/HopfAlgebra/Exponent/Braided.lean)
start directly from V and H. In characteristic zero, finite dimension and
semisimplicity of both suffice for the cubic bound and for the sharper
bound when H is triangular. In arbitrary characteristic, `braided_cubic`
also assumes cosemisimplicity of both.

[Corollary 4.4](https://arxiv.org/pdf/math/9812151v2#page=6) assumes
cosemisimplicity only for H. Over each field k, [`braidedCubic_iff`](../../CatLib/HopfAlgebra/Exponent/Involutivity.lean)
proves that the printed cubic assertion for all H and V is equivalent to
involutivity of every finite-dimensional semisimple ordinary Hopf algebra
over k. One implication specializes to H = k and the trivial action and
coaction. The other applies involutivity to V # H. The general positive
characteristic assertion remains unresolved here.
