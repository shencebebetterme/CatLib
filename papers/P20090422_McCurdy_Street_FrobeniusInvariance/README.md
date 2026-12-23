# What Separable Frobenius Monoidal Functors Preserve

Micah Blake McCurdy and Ross Street, [arXiv:0904.3449v4](https://arxiv.org/abs/0904.3449v4). [Lean reader](Main.lean) · [axiom audit](../../Tests/FrobeniusInvariance.lean).

## Theorems 3.1 and 3.3

[Typed diagrams](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Syntax.lean) retain parentheses, unit objects and the associators in the overlap moves. A label gives each box a morphism. Preservation equates evaluation after conjugating the labels with conjugation of the evaluated morphism.

The [original two criteria](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Components.lean) take a contraction presentation `s.Components n`. A connected piece is assembled by gluing along nonempty words as in Figures 2 and 5. Independent pieces can be placed side by side or joined along an empty seam. The empty diagram has zero pieces. Rebracketing and unit moves are allowed throughout.

* Separable Frobenius invariance holds exactly when `n = 1`. For the converse a functor into natural-number matrices counts two-colorings. Each connected component contributes a factor of two, including components with no free ends. Conjugation of the whole diagram gives exactly two.
* Frobenius invariance holds exactly when `n = 1` and `s.excess = 0`. Within a connected piece each join of width p contributes p − 1 to the excess, so vanishing means precisely a tree. A second functor detects excess by an integer weight.

The forward proofs work across universes. For the iff statements, testing categories with objects in `Type 1` and homs in `Type` suffices. The [unrestricted criteria](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Progressive/Criteria.lean) take any progressive diagram in the paper’s strip description. The input requires no contraction certificate. The [sweep](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Progressive/Strips.lean) covers every constructor of the typed diagram syntax. A block retains both evaluations and the bijection on labels, so associators and unitors are accounted for even in a non-strict category.

At each cut the [normalization](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Progressive/Sweep.lean) keeps disjoint through boxes, insertions with empty input and deletions with empty output. The next strip either slides past a disjoint box or [merges across an overlap](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Progressive/Merge.lean). The proof terminates by induction on the number of through boxes and on the certificate of the preceding cut. A closed piece doubles the entire [test matrix](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Progressive/Closed.lean) even when trapped inside a face. No scalar is commuted through a wire in the original category. In the connected case `Diagram.contract` constructs an equivalent connected presentation. When the excess is zero, `Diagram.contract_tree` constructs one using only single-wire seams.

## From strips to the incidence graph

The input is the combinatorial strip description on [page 6](https://arxiv.org/pdf/0904.3449v4#page=6), after separating the nodes by height. The [incidence multigraph](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Network/Incidence.lean) is constructed recursively. Every box gives a vertex, including a box with no inputs or outputs. Identity wires are subdivided by bivalent vertices. Composition inserts one edge for each joined port. The edge list retains parallel edges. Rebracketing changes only the port lists.

The [graph criteria](../../CatLib/CategoryTheory/Monoidal/StringDiagram/Network/Connectivity.lean) use nonemptiness and undirected reachability for connectedness. A tree is a connected graph with one more vertex than internal edges. The proofs identify each matrix entry with the number of vertex assignments compatible with its boundary colors and show that the sum is $2^{\#\text{components}}$. Lean also identifies excess with $E-V+1$. Thus `separable_iff_connected` and `frobenius_iff_tree` use the graph of the original diagram, and `connected_contraction` and `tree_contraction` produce the corresponding presentations with the same boundary.

## Yang–Baxter operators

[Corollaries 3.2, 3.6 and 3.7](../../CatLib/CategoryTheory/Monoidal/YangBaxterTransport.lean) follow by evaluating the two overlaps on three wires. The initial two operators require only the Frobenius laws. Separability allows arbitrary suffixes on either side of an equation, hence the braid equation and preservation of weak operators.

[Proposition 3.8](https://arxiv.org/pdf/0904.3449v4#page=11) fails as stated. In sets all idempotents split. On the two-element set take the idempotent and both operators to be the constant map on pairs with value (false, false). All the weak axioms hold, since adjacent resets in either order reset all three bits. Yet this operator is noninvertible.

For any Frobenius monoidal functor into a cartesian monoidal category, the two mixed laws at the middle tensor unit give the two projections of the [tensor comparison followed by the opmonoidal comparison](../../CatLib/CategoryTheory/Monoidal/FrobeniusCartesian.lean). This composite is the identity. Separability supplies the reverse identity. Thus conjugation preserves invertibility. The [checked counterexample](Proposition38.lean) allows an arbitrary isomorphism between the image object and the two-element set.

## Prebimonoidal functors

[Propositions 3.9 and 3.10](../../CatLib/CategoryTheory/Monoidal/Prebimonoidal.lean) first hold pointwise for an arbitrary morphism on the middle two of four wires. Compatibility composes by naturality. For separable Frobenius functors, the conjugated crossing satisfies compatibility by connectedness of a diagram with five boxes. The [family version](../../CatLib/CategoryTheory/Monoidal/YangBaxterFamily.lean) includes naturality and the three-color braid equation on a functor with arbitrary source category.

[Proposition 3.11](../../CatLib/CategoryTheory/Monoidal/PrebimonoidalBraiding.lean) characterizes braidedness for a fixed strong monoidal structure. With units on both outside wires, cancellation recovers the braiding equation on the middle wires. The resulting braided functor retains the given monoidal structure.

## Weak bimonoids and distributive laws

[Corollary 3.4](../../CatLib/CategoryTheory/Monoidal/WeakBimonoid.lean) transports all five equations in (2.11)–(2.13) to the canonical monoid and comonoid structures on FA. The reader uses the paper’s definition of braidedness by conjugation and derives the needed compatibility in each direction. Associativity and coassociativity allow the left sides of the counit and unit equations to use the first two wires.

* The [multiplicativity proof](../../CatLib/CategoryTheory/Monoidal/BraidedFrobenius.lean) works even when only the lax structure preserves braidings. Crossing the first two outputs converts the middle crossing to a block crossing via the hexagon. Naturality then allows the two Frobenius identities to apply.
* The [weak unit and counit](../../CatLib/CategoryTheory/Monoidal/WeakBimonoidEquations.lean) diagrams are trees when the middle operation is treated as a single label. For the two inverse crossings the proof uses the lax braiding equation and its oplax counterpart at A.

[Corollary 3.5](../../CatLib/CategoryTheory/Monoidal/WeakDistributiveLaw.lean) transports both multiplication equations (2.7)–(2.8) and the weak unit equation (2.10) for two possibly different monoids. No braiding is required.
