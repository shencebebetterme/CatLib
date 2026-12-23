# Isocategorical groups

Pavel Etingof and Shlomo Gelaki, [arXiv:math/0007196](https://arxiv.org/abs/math/0007196).

[Reader](Main.lean) · [Axiom checks](../../Tests/IsocategoricalGroups.lean) · [Queue](../../docs/papers/Expansion.md)

## Classification

For finite groups G and H, `CatLib.Isocategorical.classification` proves both directions of Theorem 1.3. The categorical side asks for a complex-linear tensor equivalence of the actual finite-dimensional representation categories. The other side asks for a normal abelian A of order 2^(2m), a G-invariant perfect alternating pairing on the characters of A, and an isomorphism from H to the group with multiplication (3).

* [Datum](../../CatLib/GroupTheory/IsocategoricalDatum.lean) uses the inverse of the paper's J as tensor comparison j. The scalar on the χ-weight space is u(x,χ) = z(x)(xχ)⁻¹. [Equation (2)](../../CatLib/GroupTheory/IsocategoricalCocycle.lean) is stated in the paper's coordinates. The proof constructs a bilinear representative and checks [independence of choices](../../CatLib/GroupTheory/IsocategoricalChoices.lean) both in twisted H² and up to group isomorphism.
* The [tensor equivalence](../../CatLib/Models/FiniteGroupRepresentations/IsocategoricalFunctor.lean) preserves the vector spaces and scales the group operators on each weight space. Fullness follows by restricting back to A. Equality of global Frobenius–Perron dimensions gives essential surjectivity.
* Conversely, transport the symmetry from Rep(H) to Rep(G). Evaluating it against the regular representation gives a grading by G. The nonzero degrees form A. Symmetry supplies the pairing and the [trace calculation](../../CatLib/Models/FiniteGroupRepresentations/TransportedSymmetry.lean) gives alternation. The new functor preserves this transported symmetry. [Tannaka reconstruction](../../CatLib/Models/FiniteGroupRepresentations/SymmetricTwist.lean) identifies H with the modified group.
* For n the odd part of |A| the power map p(a) = aⁿ has 2-primary image. The new pairing is p R p*. [Reduction](../../CatLib/GroupTheory/IsocategoricalReduction.lean) identifies the two group laws after a change of cochains. The [square-order argument](../../CatLib/GroupTheory/IsocategoricalOrder.lean) uses the regular element criterion for simple twisted group algebras.

[Corollary 1.4](../../CatLib/Models/FiniteGroupRepresentations/CategoricalRigidity.lean) includes categorical rigidity for all simple groups and whenever 4 does not divide the order. A nonrigid group must contain a proper normal subgroup with the indicated pairing and m positive.

## The affine symplectic example

The [hyperbolic model](../../CatLib/GroupTheory/BinaryHyperbolic.lean) uses the additive group of Y × Y* over the field of two elements. The character pairing takes the values ±1. Its automorphism group preserves exactly the usual symplectic form. The [example](../../CatLib/Models/FiniteGroupRepresentations/AffineSymplecticExample.lean) proves Theorem 1.2 for dim Y ≥ 2, including the stated range dim Y ≥ 3.

Here is a direct proof of [Theorem 4.1](../../CatLib/GroupTheory/AffineSymplecticClass.lean). If the extension class vanished, there would be a multiplicative lift of the symplectic action on the twisted group algebra. The [transvection](../../CatLib/GroupTheory/TransvectionObstruction.lean) along v has order two, forcing the lift to act nontrivially on the basis line indexed by v. Commutation with perpendicular transvections forces it to fix the lines indexed by w and w + v for any independent perpendicular w. Their product spans the line indexed by v, a contradiction.

An [abstract isomorphism](../../CatLib/GroupTheory/AffinePseudosymplectic.lean) would give a homomorphism from the original affine group onto the linear group with abelian kernel. [Restriction to the linear complement](../../CatLib/GroupTheory/AffineSymplecticKernel.lean) is injective, so this would produce a splitting.

## The Weil representation

[Schrödinger operators](../../CatLib/GroupTheory/Weil/Schrodinger.lean) on functions on Y form a basis of the full endomorphism algebra by trace orthogonality. The [phase](../../CatLib/GroupTheory/Weil/Phase.lean) uses the same bicharacter J for both the twisted group law and the operator product. Lifting the resulting [algebra action](../../CatLib/GroupTheory/Weil/Action.lean) gives a projective representation in dimension 2^(dim Y).

[Proposition 6.1](../../CatLib/GroupTheory/Weil/Intertwiners.lean) identifies the two intertwiners up to scalar and proves all three identities. The form identifies vectors with characters as in Remark 6.2. `defect_spec` computes the correction in equation (2), and `weil_split` recovers the operator Tχ A(g) up to scalar.

[Proposition 6.3](../../CatLib/GroupTheory/Weil/Heisenberg.lean) identifies APs with the automorphisms fixing the fourth roots of unity pointwise. The [central product](../../CatLib/GroupTheory/Weil/CentralProduct.lean) is the quotient of E × ℤ/4 by the two elements in `kernel`. Its irreducible representation sends the central generator to i. The equality `weil_comparison` intertwines the action of every automorphism with conjugation by the Weil operator.

The [orthogonal preimage](../../CatLib/GroupTheory/Weil/Pseudosymplectic.lean) in §6.4 is exactly the subgroup preserving E. The polarization equation alone gives a unique lift for each pair of a linear automorphism and a phase function. Conversely every element of this subgroup supplies such a function. We write the product in linear-part-first order, with quadratic term Q(g′v) + Q′(v) as determined by composing the displayed actions on T. The inner automorphisms correspond to translations, and the outer quotient is Sp.

[Remark 6.4](../../CatLib/GroupTheory/Weil/OrthogonalObstruction.lean) holds for dim Y ≥ 3. The projection from Ps onto the orthogonal group has kernel V and no group section. Take the three vectors a, b, c given by pairing distinct basis vectors with their duals. The transvections along a, b, c and a + b + c preserve the quadratic form and commute. Under a putative splitting, the lift of the first transvection must fix the three operator lines for b, c and a + b + c pointwise. Their product forces it to fix the line for a pointwise as well, contradicting the order-two relation.

The positive characteristic variant in Theorem 3.10, the application to triangular Hopf algebras in §5 and the alternative proof using the external degree bound in §6.2 are outside the current reader.
