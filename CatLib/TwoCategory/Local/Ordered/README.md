# Local modules in ordered Gray monoids

For an abelian group `G` and subgroup `H`, take subsets of `G` ordered by
inclusion and multiply them pointwise. Condensing the algebra `H` gives
the powerset of `G ⧸ H` as a **braided Gray monoid**. The objects with
duals are exactly the single cosets. The empty module has no dual.
These assertions are [`quotientBraided`, `dual_iff_coset` and
`not_all_duals`](Quotient.lean).

For a concrete calculation, take the additive group of integers and the
subgroup of even integers. The four local objects are the empty set,
the evens, the odds and all integers. The evens are the tensor unit.
The odds tensored with themselves give the evens. Inclusions give
nonidentity 1-cells, such as the inclusion of the evens in all integers.
Lean uses multiplicative notation for the general theorem.

## Entry points

```lean
import CatLib.TwoCategory.Local.Ordered.Interfaces
import CatLib.TwoCategory.Local.Ordered.Terminal

open CategoryTheory
open CatLib.TwoCategory.Gray CatLib.TwoCategory.Gray.Ordered
open CatLib.TwoCategory.Gray.Ordered.Alg
open scoped Pointwise

variable {G : Type*} [CommGroup G] (H : Subgroup G)

example : StrictBraidedEquivalence
    (Local.braiding (subgroup H) (powersetBraiding G))
    (powersetBraiding (G ⧸ H)) := quotientBraided H
```

The two imports expose the entire ordered development.
[The standalone client](../../../../Tests/OrderedLocal.lean) checks the
public interfaces and audits the axioms of 40 declarations.

## Hypotheses and conventions

The ambient type `P` has `[PartialOrder P]`, `[Monoid P]`,
`[MulLeftMono P]` and `[MulRightMono P]`. The Gray monoid `gray P`
uses `LocallyDiscrete P`. A 1-cell records an inequality. Parallel
1-cells are equal and 2-cells are identities. A braiding `b` implies
commutativity by [`braiding_iff`](../../Gray/Braided/Ordered.lean).
The interface construction works before imposing a braiding.

An object `S : Alg P` carries an algebra structure on `a = S.obj`.
The unit and multiplication imply `1 ≤ a` and `a * a = a`.
A right action on `x` exists precisely when `x * a = x`. An interface
`S ⟶ T` has a left `T`-action and a right `S`-action. Consequently
`(x ≫ y).val = y.val * x.val` in the Morita bicategory.

The definitions use the right-module and holonomy conventions of
[Décoppet and Xu, *Local Modules in Braided Monoidal 2-Categories*](https://arxiv.org/abs/2307.02843),
Definitions 1.5.1 and 2.1.1, Lemma 2.1.5 and equation (24).
The general pastings live in [`Local/Gray`](../Gray). Thinness
discharges equality of parallel pastings after their boundaries have
been constructed.

## Results and proof dependencies

Arrows in this graph run from prerequisite to consumer. The graph
shows the imports internal to this folder.

```mermaid
flowchart LR
  Right --> Actions
  Actions --> Tensor
  Actions --> Subgroup
  Tensor --> Separable
  Tensor --> Maps
  Separable --> Basic
  Maps --> Basic
  Basic --> Hom
  Basic --> Monoidal
  Monoidal --> Successive
  Hom --> Morita
  Successive --> Morita
  Morita --> Center
  Center --> Interfaces
  Subgroup --> Interfaces
  Subgroup --> Quotient
  Successive --> Quotient
  Quotient --> Terminal
```

| Construction | Lean result and scope |
|---|---|
| Right modules | [`rightAdjunction`, `extensionAdjunction`, `rightBiequivalence`](Right.lean) give free modules, change of scalars and transport by inverse interfaces. [`rightOrderIso`](Actions.lean) identifies the fixed points with coherent right actions. |
| Interfaces | [`interfaces`, `interfacesWatts`](Actions.lean) identify commuting actions with the existing Morita hom order and with equivariant maps of external modules. [`Interface.Map.toRight` and `toLeft`](Maps.lean) recover both module maps. |
| Relative products | [`Relative.universal`](Tensor.lean) represents balanced arrows by an equivalence of hom categories. `Relative.universal_post` gives naturality under postcomposition. The parallel maps are equal, so the projection is an identity. `Relative.mappedIsColimit` verifies preservation by every functor. |
| Separability | [`multiplicationIso`](Separable.lean) is a bimodule isomorphism. `multiplicationEquivalence` gives the underlying adjoint equivalence, and `separable` proves CatLib's ordinary bimodule-section predicate. |
| Holonomy | [`Local.holonomyEquiv`](Basic.lean) compares holonomies with the interface maps between positive and negative induction. Both are unique. [`Local.localHomEquivalence`](Hom.lean) realizes the local hom category by maps satisfying equation (24) and their module 2-cells. |
| Tensor and duality | [`Local.tensorUniversal`, `Local.braiding`, `Local.underlying_cross`, `Local.induction_braided`](Monoidal.lean) construct the relative product, its inherited braiding and braided induction. `Local.dual_iff` tests `x.obj * y.obj = S.obj`. `Local.hasDuals` transfers ambient duals. |
| Successive condensation | [`algebraEquiv`](Successive.lean) classifies internal algebras by an algebra `T` and a map `S.alg.Hom T.alg`. `successiveBraided` identifies iterated condensation with condensation along `T`. `successive_induction` compares the full induction pseudofunctors. These are the ordered forms of Décoppet–Xu Lemma 3.2.1 and Proposition 3.2.2. |

## Morita transport and subgroup interfaces

There are two distinct levels of transport.

* In a braided ordered ambient monoid, [`Local.centerBraided`](Morita.lean)
  identifies the local modules with the ordered corner center.
  `Local.drinfeld` and `Local.drinfeld_braided` compare the ordinary
  category with Mathlib's Drinfeld center of `EndMonoidal S`.
  `Local.morita_iff_eq` shows that equivalent algebras here are equal.
* For a possibly noncommutative ambient monoid, inverse bimodules
  `x : S ⟶ T` and `y : T ⟶ S` act by `z ↦ x.val * z * y.val`
  on the commutative corner centers. [`CondensedCenter.interfaces`](Center.lean)
  transports the bicategories of algebras and interfaces in these centers.
  `CondensedCenter.braided` transports local modules over corresponding
  algebras, and `CondensedCenter.induction` compares free induction.

For arbitrary subgroups of any group, [`interfaceCosets`](Interfaces.lean)
identifies the ordered interfaces from `H` to `K` with subsets of
the double coset space `K ∖ G / H`. An invertible interface is a
single coset with `K * {g} = {g} * H` by `invertible_coset`.
`morita_iff_conjugate` proves the equivalence with conjugacy, and
`conjugateCondensation` applies the center transport to that interface.

## Terminal boundaries and limits

[`Local.terminal_iff`](Terminal.lean) identifies the terminality
condition with `∀ x, x * S.obj = S.obj`. For such an algebra,
`Local.boundary_unique` proves uniqueness and
`Local.boundaryInterfaces` gives a biequivalence from its interfaces
to any fixed algebra to the one-object bicategory. Restricting an
abelian group's powerset to **nonempty** subsets makes the whole
group absorbing. `whole_iff` characterizes it as the unique terminal
condensate. The restriction matters because the empty subset survives
condensation in the full powerset.

This terminal target is the one-object ordered Gray monoid. The
fusion-theoretic Lagrangian condition of Décoppet–Xu §3.3 uses
`2Vect`. The ordered examples are generally outside the linear
semisimple setting. `collapse_of_local_zero` shows that zero objects
in all hom categories already force a singleton order for an inhabited
model, and `not_simple_identity` rules out simplicity of the identity
1-cell whenever the endomorphism category has zero morphisms.
