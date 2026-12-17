# Isocategorical groups

Pavel Etingof and Shlomo Gelaki, [arXiv:math/0007196](https://arxiv.org/abs/math/0007196).

[Reader](Main.lean) · [Axiom checks](../../Tests/IsocategoricalGroups.lean) · [Queue](../../docs/papers/Expansion.md)

## Classification

For finite groups G and H, `CatLib.Isocategorical.classification` proves both directions of Theorem 1.3. The categorical side asks for a complex-linear tensor equivalence of the actual finite-dimensional representation categories. The other side asks for a normal abelian A of order 2^(2m), a G-invariant perfect alternating pairing on the characters of A, and an isomorphism from H to the group with multiplication (3).

* [Datum](../../CatLib/GroupTheory/IsocategoricalDatum.lean) uses the inverse of the paper's J as tensor comparison j. The scalar on the χ-weight space is u(x,χ) = z(x)(xχ)⁻¹. [Equation (2)](../../CatLib/GroupTheory/IsocategoricalCocycle.lean) is stated in the paper's coordinates. The proof constructs a bilinear representative and checks [independence of choices](../../CatLib/GroupTheory/IsocategoricalChoices.lean) both in twisted H² and up to group isomorphism.
* The [tensor equivalence](../../CatLib/Models/FiniteGroupRepresentations/IsocategoricalFunctor.lean) preserves the vector spaces and scales the group operators on each weight space. Fullness follows by restricting back to A. Equality of global Frobenius–Perron dimensions gives essential surjectivity.
* Conversely, transport the symmetry from Rep(H) to Rep(G). Evaluating it against the regular representation gives a grading by G. The nonzero degrees form A. Symmetry supplies the pairing and the [trace calculation](../../CatLib/Models/FiniteGroupRepresentations/TransportedSymmetry.lean) gives alternation. The new functor preserves this transported symmetry. [Tannaka reconstruction](../../CatLib/Models/FiniteGroupRepresentations/SymmetricTwist.lean) identifies H with the modified group.
* For n the odd part of |A| the power map p(a) = aⁿ has 2-primary image. The new pairing is p R p*. [Reduction](../../CatLib/GroupTheory/IsocategoricalReduction.lean) identifies the two group laws after a change of cochains. The [square-order argument](../../CatLib/GroupTheory/IsocategoricalOrder.lean) uses the regular element criterion for simple twisted group algebras.

[Corollary 1.4](../../CatLib/Models/FiniteGroupRepresentations/CategoricalRigidity.lean) includes categorical rigidity for all simple groups and for all orders prime to 4 or twice an odd number. A nonrigid group must contain a proper normal subgroup with the indicated pairing and m positive.

Theorem 1.2, the application to triangular Hopf algebras in §5 and the further representation theory of §6 are outside the current reader.
