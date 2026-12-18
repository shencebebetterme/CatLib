# Hopf polyads

Alain Bruguières · [arXiv:1511.04639v2](https://arxiv.org/abs/1511.04639v2) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/HopfPolyads.lean)

## The lift and the fundamental theorem

[Polyad](../../CatLib/CategoryTheory/Monoidal/Polyad.lean) works over an arbitrary indexing category. The comparison for two arrows takes a proof identifying their composite. This makes the associativity law independent of a choice of parenthesization.

* Propositions 2.10, 2.12 and 2.14. The lift takes identity algebras as fibers. Its arrows are constructed by reflexive coequalizers, and its unit is invertible. The forgetful functors create the required coequalizers. Flattening is a monoidal equivalence with identity comparisons on the underlying families.
* Theorem 2.20. Each one-sided Hopf condition passes to the lift. The proof balances the innermost variable of the fusion operator first. The resulting projection formula gives invertibility of the tensor comparison even without transitivity.
* Theorem 2.22. For either handedness, transitivity also gives invertibility of the unit comparison and the multiplication, hence a strong comonoidal action-type polyad. The right-handed proof derives right tensor conservativity from the left-handed hypothesis by the coalgebra cofork of Proposition 1.4.

## The graded center

[TensorGrading](../../CatLib/CategoryTheory/Monoidal/Polyad/Center/Grading.lean) uses natural orthogonal projectors with finite support on each object. The product axiom is expressed on homogeneous objects. Local boundedness means that each graded component is finite abelian over the ground field. The grading group can be infinite.

1. [Theorem 8.1(1)](../../CatLib/CategoryTheory/Monoidal/Polyad/Center/Application.lean). A projective generator of each component gives a finite presentation of its coend. The coefficient for a test object A of degree g⁻¹ is Aᘁ ⊗ (X ⊗ A). Its right dual has degree g. The component functors preserve colimits. Both fusion operators are invertible by crossing a test object or its dual.
2. Theorem 8.1(2). The [ordinary center](../../CatLib/CategoryTheory/Monoidal/Polyad/Center/Modules.lean) and the [relative center](../../CatLib/CategoryTheory/Monoidal/Polyad/Center/Relative.lean) are monoidally equivalent to the module and neutral algebra categories respectively. The comparison is given by restriction to homogeneous objects. The reverse construction extends crossings along finite decompositions.
3. Theorem 8.1(3–4). Nonvanishing in every degree implies transitivity. The lifted action is a CatLib monoidal group action on the neutral algebra model of the relative center. Its [equivariantization](../../CatLib/CategoryTheory/Monoidal/Polyad/Center/Equivariantization.lean) is monoidally equivalent to the ordinary center. The action stays on that model as in the theorem.

The reader records equivalences with explicit tensor data. It does not assert literal equality of categories. The independent developments of the bicategory of polyads, sums of the arrow functors, Hopf representations and polybialgebras are outside this reader.
