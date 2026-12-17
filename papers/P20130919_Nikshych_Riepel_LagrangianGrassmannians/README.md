# Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories

Dmitri Nikshych and Brianna Riepel · [preprint](https://arxiv.org/abs/1309.5026v2) · [Lean reader](Main.lean)

For a finite group G, work over ℂ in the center of G-graded vector spaces. The acting group is the group of linear braided autoequivalences up to monoidal natural isomorphism, the center formulation of the paper.

* **Sections 4 and 6.** Every linear tensor autoequivalence is monoidally isomorphic to a degree pullback followed by a scalar tensorator. In these coordinates Proposition 6.5 detects the kernel of induction. The regular bundle has functions on G in every degree. Its projections force the degree permutation to be inner. Its multiplication evaluated at one nonzero coordinate supplies the coboundary witnessing triviality in H².
* **Remark 6.6 and Lemma 6.10.** Induction is injective for a braided base and has image the stabilizer of Rep(G) for the pointed base. More generally, its image for any fusion category in characteristic zero consists of the classes preserving the canonical algebra. The proof descends an equivalence through free modules and uses uniqueness of the braided lift.
* **Remark 7.5.** A nonzero associator class strictly decreases the number of indecomposable module classes on the same group. Apply Burnside's lemma to the action on subgroup and cochain data. On each subgroup with fixed points, divide by one fixed cochain to inject into the untwisted fixed points. The identity term loses the entire contribution of the full subgroup. Morita invariance now forces the twist to vanish. Keeping track of the action on the function algebra recovers G itself.
* **Proposition 7.6.** The Grassmannian and its distinguished subset are stable under the action. For each braided copy of Rep(G), a marked equivalence detects its simple constituents by the unit multiplicity after forgetting the half-braiding. Composing two such equivalences proves transitivity.
* **Equation (31).** The index of the stabilizer equals the cardinality of the distinguished subset. The acting group is finite, so the order is the product of the orbit size and the stabilizer order.
* **Stabilizer.** An autoequivalence preserves the canonical copy of Rep(G) if and only if it preserves the canonical algebra as an algebra. The proof identifies this algebra by unit multiplicity. If G has no nontrivial normal abelian subgroup, the classification of Naidu and Nikshych gives a singleton Grassmannian, so the stabilizer is the entire group (the geometric step in Corollary 7.8).
* **Corollaries 6.9, 7.7 and 7.8.** The stabilizer is isomorphic to H²(G,ℂˣ) ⋊ Out(G), with the action given by inverse pullback. The cohomology group is Mathlib's group cohomology written multiplicatively. Thus the order of the braided automorphism group is |H²(G,ℂˣ)| · |Out(G)| · |L₀(G)|. In the absence of nontrivial normal abelian subgroups we obtain the semidirect product for the whole group.

The bimodule parameterization, comparison with the relative tensor product law and individual group computations remain outside this reader.

[Twist rigidity audits](../../Tests/TwistRigidity.lean) · [Action audits](../../Tests/LagrangianGrassmannian.lean)
