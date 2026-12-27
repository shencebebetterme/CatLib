# Phase 9 · Structure of fusion 2-categories

[Import](Structural.lean) · [Paper guide](../../docs/papers/Structural.md) · [Examples and axiom checks](../../Tests/InfluentialStructural.lean)

[Classification](Structural/Classification.lean) compares the space of marked multifusion 2-categories with the homotopy pullback of the Witt-class and restriction maps. The [identifying square](Structural/CenterDiagram.lean) uses a faithful dominant functor between symmetric multifusion categories. For a fusion 2-category both of these are fusion. See [the paper guide](../../docs/papers/Structural.md#p108) for the universe and marking conventions.

[The one-object construction](Classification/Multifusion.lean) turns the two linear tensor actions into a Gray category. Taking endomorphisms of its sole object recovers both actions and the same interchanger. The [loop braiding](Gray/LoopInterchange.lean) is the inverse interchange on the swapped pair, so the classification uses the original braided category of unit loops.

Start with the comparison at the tensor unit. For a Gray fusion 2-category `G` over an algebraically closed field of characteristic zero, it sends an object `X` to the module category `G.unit ⟶ X` over the braided fusion category `EndMonoidal G.unit`. The comparison is a biequivalence of underlying bicategories **exactly when the input is connected**. Without connectedness it still reconstructs the entire unit component.

The [Gray suspension](Suspension/GrayCompletion.lean) starts with the single-object delooping on positive words, adds finite sums and splits condensations. For a braided fusion category small in the same universe as the field, the resulting multifusion Gray monoid has simple generating unit and recovers the original braided category as its loops. [Reconstruction](Suspension/Connected.lean) uses right modules over the reverse-order endomorphism category. The tensor product lives on the completed Gray monoid.

For a braided multifusion category over an algebraically closed field of characteristic zero, [relative Deligne products](Suspension/ModuleProduct.lean) of finite semisimple right modules are again finite semisimple right modules. In [algebra presentations](Suspension/AlgebraProduct.lean), the balanced functor tensors the underlying objects and every slice in the second variable is right linear. This gives the product on objects. Coherent associators and unitors for this module model remain separate from the Gray construction.

[Classification by loops](Suspension/Classification.lean) compares connected fusion 2-categories in this universe. A linear braided equivalence of the loops gives a common delooping. Completing both maps gives a zigzag of strict Gray monoid maps inducing biequivalences, with all intervening Gray monoids multifusion. Conversely each such map induces a linear braided equivalence of loops.

```lean
import CatLib.TwoCategory.Structural
open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.IsMultifusion.transparent_iff_retract
#check Gray.IsMultifusion.Marking.square
#check Gray.IsFusion.classification
#check Gray.IsFusion.componentReconstruction
#check Gray.IsFusion.regularLoops_functor
#check Gray.IsFusion.reconstruction_iff
#check Suspension.exists_connected
#check Gray.IsFusion.equivalent_iff_omega
#check Condensation.equivalent_iff_morita
#check Structural.connected_of_summands
#check Structural.Resolution.reduction
#check Structural.Rigidity.finite_bounded_rank
#check Structural.Symmetry.kernel
#check Structural.classifyAdd
```

## Which theorem applies?

| Input | Conclusion | Details |
| --- | --- | --- |
| Two condensations from one object, local finite semisimplicity and adjoints | Their targets are equivalent iff the two separable loop algebras are Morita equivalent | [Condensates](Structural/Connected/Presentation.lean) |
| A Gray fusion 2-category | Its unit component is a connected Gray fusion 2-category with the inherited tensor and duals | [Unit component](Structural/Connected/README.md) |
| Finitely many simple components, adjoints, local finite semisimplicity, algebraically closed ground field of characteristic zero | Componentwise dimension, invariant under biequivalence, nonzero iff a simple exists | [Dimension](Structural/Dimension/README.md) |
| A fourth cocycle of a finite ordinary group over an algebraically closed field | A finite abelian-kernel surjection with an explicit primitive for the pullback | [Cover](Structural/Cover/Trivialization.lean) |
| Scalar pointed models over an algebraically closed field | Finitely many equivalence classes up to any given rank | [Classification](Structural/Rigidity/Rank.lean) |
| Scalar models over power series in characteristic zero | A monoidal biequivalence to the constant model, preserving the closed fibre | [Formal rigidity](Structural/Rigidity/Formal.lean) |
| Nondegenerate braided fusion categories over an algebraically closed field of characteristic zero | Complete central actions on regular modules detect ordinary Witt equivalence | [Witt classes](Structural/Witt/Relation.lean) |

## The connected Morita problem

Use [Décoppet, §4.2](https://arxiv.org/pdf/2211.04917#page=30) and [Décoppet–Sanford, §4.3](https://arxiv.org/pdf/2412.15019#page=36). The theorem seeks a connected **Morita representative** even for disconnected input. Restriction to the unit component, by itself, does not construct the required inverse bimodules.

For a candidate bimodule bicategory, let `U` forget the actions, let `F` assign free bimodules and let `A` be its simple regular object. The [support argument](Structural/Cover/Connectivity.lean) uses the following precise inputs.

* Both bicategories have locally finite semisimple hom categories and adjoints. The source of `F` has finite sums and simple decompositions.
* There are equivalences `(F X ⟶ Y) ≌ (X ⟶ U.obj Y)`. The functors of `U` on endomorphism categories are faithful.
* For simple `X` the transpose of the identity of `F X` is simple. In the algebra application one wants the insertion of the algebra unit on both sides. The [summand theorem](Structural/Cover/Summands.lean) derives simplicity from a direct sum presentation of this inclusion over an algebraically closed field.

The proof detects a simple summand of `U.obj Y` for each simple `Y`. Its free object is simple and linked to `Y`. When `U.obj A` generates, the same free object links to `A`. Conversely, a connected target gives all the required links in the source by transposition. In the graded case [comparison_iff](Structural/Cover/Comparison.lean) therefore tests the full comparison by positivity of every grade of the underlying unit. It needs no global splitting assumption on graded 2-vector spaces.

## From a group cocycle to a connected block

Let `π` be a fourth cocycle on `G` with values in `kˣ`. The construction has four steps.

1. [Torsion](Structural/Rigidity/Torsion.lean) puts a representative in the group-order roots of unity. The [covering group](Structural/Cover/Extension.lean) has elements consisting of a degree and a two-variable table, equal to one along both axes. Associativity follows from the cocycle equation. The projection `p : E →* G` is onto, the kernel is abelian and the pullback is `δj`. A nonzero original class rules out every homomorphic section.
2. [The graded object](Structural/Cover/Block.lean) has fibre the category of vector spaces graded by the lifts of that degree. Its lines multiply by multiplication in `E`. It generates the graded bicategory. [Each lift](Structural/Cover/Summands.lean), including the identity, gives a simple summand inclusion.
3. [Two-sided transgression](Structural/Cover/Pullback.lean) uses the action `g ↦ l(x)⁻¹ g r(x)`. The prism has a boundary given by the two endpoint cocycles. Correcting by the two primitives gives a groupoid three-cocycle. For the cover the action is transitive, with [identity stabilizer](Structural/Cover/Symmetry.lean) `P = E ×_G E`. The restricted twist is the ratio of the two pullbacks of `j`. The diagonal subgroup trivializes it.
4. Over an algebraically closed field of characteristic zero the bicategory of finite semisimple module categories over the twisted category of `P`-graded vector spaces is connected. The diagonal subgroup gives a simple generator. The [multiplicity equivalence](Structural/Cover/Neutral.lean) identifies the underlying diagonal category with the neutral fibre in 2Vect. For each pair of lifts `(a,b)` it identifies the action functor, naturally in the module object, with permutation of multiplicity spaces by `n ↦ a n b⁻¹`. The functor is naturally isomorphic to the identity exactly for diagonal pairs centralizing the kernel. This is a test for each element separately, with no simultaneous choice of trivializations. The comparison at this object is locally an equivalence and becomes a biequivalence given condensation completeness of the block.

In [the binary cup example](Structural/Cover/Klein.lean) over the complex numbers, `|G| = 4` and each table has nine independent signs. The kernel therefore has size 512 and the nonsplit cover has order 2,048. The stabilizer has order `4 · 512² = 1,048,576`. By [the dimension calculation](Structural/Cover/Comparison.lean) the connected block contributes its reciprocal exactly once. The [client](../../Tests/InfluentialStructural.lean) verifies that multiplying by the square of the diagonal rank gives `1/4`.

The missing step is to build the separable algebra in the completed twisted monoidal 2-category, identify its bimodules with this block and produce the Morita witness. The linear equivalence on the neutral fibre leaves that identification open.

## Extensions, symmetries and Witt theory

The [scalar classification guide](Structural/Rigidity/README.md) explains how the grading sequence, fourth class and marked neutral inclusion enter the extension problem. A split extension can still obstruct extending a fourth cocycle. The [swap example](Structural/Rigidity/Wreath.lean) proves this for a group of order 32.

The [group of symmetries](Structural/Symmetry.lean) uses composition of unital monoidal comparisons modulo tensorator modifications. Its degree map has kernel `H³(G,A)` as a group. Its image consists of precisely those automorphisms preserving `[π]` in `H⁴(G,A)`. Reduction of formal series in characteristic zero gives a group isomorphism commuting with degrees. The construction concerns normal scalar-preserving maps. A full Brauer–Picard theory would also have to account for arbitrary invertible bimodule 2-categories.

For [central actions](Structural/Witt/Action.lean) the folded product of two braided inputs acts by translation on the regular module over a center. Local equivalence of the delooped action is equivalent to a braided equivalence with that center. [The quotient](Structural/Witt/Relation.lean) has tensor product for addition, braiding reversal for inverse and a unique completely anisotropic representative up to linear braided equivalence. This recovers ordinary Witt theory from the test. The higher Morita characterization, relative Witt classes and classification of invertible fusion 2-categories remain open.

## Proof dependencies

```mermaid
flowchart TD
  C["Condensations and adjoints"] --> P["Separable loop presentations"]
  C --> L["Linked simples and Morita equivalence"]
  L --> D["Dimension and nonvanishing"]
  C --> U["Unit component and duals"]
  U --> M["Comparison with modules over loops"]
  S["Support and free objects"] --> T["Graded comparison criterion"]
  M --> T
  H["Torsion representatives"] --> R["Bounded rank"]
  H --> E["Finite trivializing cover"]
  E --> B["Transgression and diagonal generator"]
  B --> K["Block dimension"]
  D --> K
  F["Cochain lifting"] --> A["Formal specialization of symmetries"]
  W["Center and regular translation"] --> V["Witt action classes"]
```

## Checking the proofs

```powershell
lake build CatLib.TwoCategory.Structural papers
foreach ($name in 'HigherConnected','HigherDimension','HigherRigidity','InfluentialStructural') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```
