# Finite graded 2-vector spaces

Use `CatLib.TwoCategory.GradedTwoVect k G` for a family of finite
semisimple linear categories. The grading set can live in an arbitrary
universe. Its fibres are `TwoVect.{u,u+1} k` for `k : Type u`.

The model follows [Décoppet, *The Morita Theory of Fusion 2-Categories*,
Example 1.3.5](https://arxiv.org/pdf/2208.08722#page=9). Here the
tensor operation uses the untwisted convolution formula. The order
of factors matters for noncommutative groups.

## Imports and dependencies

- `Basic` gives the strict bicategory, linear structure, both adjoints
  and evaluation at a grade. These work over any field and grading set.
- `Matrix` identifies a graded functor with a family of matrices of
  vector spaces. The rows and columns of each matrix are the simple
  labels of the source and target in that grade. This proves local finite
  semisimplicity for a finite grading over an algebraically closed field.
- `Sums` and `Simple` construct finite sums, decompose every object and
  identify the components of simples with the grading set. `Loops`
  constructs the linear equivalence of the endomorphism category of
  every simple with `FGModuleCat k`.
- `Condensation` constructs splittings from fibrewise splittings. For
  nonempty finite gradings, `finiteSemisimple_iff` reduces finite
  semisimplicity, including all nonunital condensation splittings, to
  exactly the same assertion for ungraded 2Vect. The splitting assumption
  on ungraded 2Vect remains open here.
- `Reindex` gives strict pullback and biequivalence along any bijection.
  `Convolution` uses Deligne products and tuple categories.
  `Rules` adds support, rank pairing, invertibility and distributivity.
- `Tensor`, `Functor` and `Exact` give convolution on 1-cells and 2-cells.
  The action on each pair of hom categories is linear and exact in
  each argument separately.

## How to compute

For a finite group, use `rank (convolution X Y) h`. The theorem
`rank_convolution` gives `∑ g, rank X g * rank Y (g⁻¹ * h)`.
The actual category in degree `h` is the direct sum over these ordered
factorizations. Its product and coproduct cones are supplied by
`fibreDirectSum`, and `pieceDeligne` supplies the universal property
for each summand. The internal enumeration `order G` makes even a large
finite grading usable with small tuple categories.

Use `ofRank k r` to realize a numerical profile and `equivalent_iff` to
compare two objects. Use `delta k g` for a copy of vector spaces in degree
`g`. The equivalence `convolution_delta k g h` realizes their product
in degree `g * h`. The test file `Tests/GradedTwoVect.lean` exercises
parity convolution, the Klein four group and noncommuting permutations.

The unit, associativity and inversion comparisons at object level use
graded rank classification. The identity and composition comparisons
for linear functors use the Deligne universal property. This development
leaves higher coherence between those choices, the monoidal structure
on the loop equivalence and 4-cocycle twists of this bicategory open.
