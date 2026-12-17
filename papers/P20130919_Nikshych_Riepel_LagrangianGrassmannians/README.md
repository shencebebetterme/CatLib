# Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories

Dmitri Nikshych and Brianna Riepel · [preprint](https://arxiv.org/abs/1309.5026v2) · [Lean reader](Main.lean)

For a finite group G, work over ℂ in the center of G-graded vector spaces. The acting group is the group of linear braided autoequivalences up to monoidal natural isomorphism, the center formulation of the paper.

* **Remark 6.6 and Lemma 6.10.** Induction is injective for a braided base and has image the stabilizer of Rep(G) for the pointed base. More generally, its image for any fusion category in characteristic zero consists of the classes preserving the canonical algebra. The proof descends an equivalence through free modules and uses uniqueness of the braided lift.
* **Remark 7.5.** A nonzero associator class strictly decreases the number of indecomposable module classes on the same group. Apply Burnside's lemma to the action on subgroup and cochain data. On each subgroup with fixed points, divide by one fixed cochain to inject into the untwisted fixed points. The identity term loses the entire contribution of the full subgroup. Morita invariance now forces the twist to vanish. Keeping track of the action on the function algebra recovers G itself.
* **Proposition 7.6.** The Grassmannian and its distinguished subset are stable under the action. For each braided copy of Rep(G), a marked equivalence detects its simple constituents by the unit multiplicity after forgetting the half-braiding. Composing two such equivalences proves transitivity.
* **Equation (31).** The index of the stabilizer equals the cardinality of the distinguished subset. The acting group is finite, so the order is the product of the orbit size and the stabilizer order.
* **Stabilizer.** An autoequivalence preserves the canonical copy of Rep(G) if and only if it preserves the canonical algebra as an algebra. The proof identifies this algebra by unit multiplicity. If G has no nontrivial normal abelian subgroup, the classification of Naidu and Nikshych gives a singleton Grassmannian, so the stabilizer is the entire group (the geometric step in Corollary 7.8).

The explicit semidirect product description of the stabilizer, the resulting cohomological order formula and group examples remain open.

[Twist rigidity audits](../../Tests/TwistRigidity.lean) · [Action audits](../../Tests/LagrangianGrassmannian.lean)
