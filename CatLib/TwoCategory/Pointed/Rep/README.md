# 2-representations and subgroup induction

Start with `Basic` in the namespace `CatLib.TwoCategory.Pointed`.
For a field `k` and group `G` in the same universe, `Rep hω` is
`ModCat k (TwistedGradedVec ω hω)`. An object is a finite semisimple
linear category equipped with a left module action. The associator
of the acting category contributes the scalar `ω(a,b,c)` on homogeneous
vectors. The cocycle need not be normalized.

## Two descriptions of the action

* `WeakAction k A` admits any monoidal source. It keeps the action
  pentagon, triangle and naturality. The 1-cells are right exact
  linear intertwiners, and the 2-cells are equivariant transformations.
  `GroupAction k G` uses `Discrete G`. `TwoGroupAction k hκ` uses a
  skeletal categorical group with possibly nontrivial action on its
  abelian coefficient group.
* `WeakAction.deloop` produces a pseudofunctor into `TwoVect`. Its
  source is `MonoidalSingleObj Aᴹᵒᵖ` because the composite `T(b) ≫ T(a)`
  acts by `ab`. `actEquivalence` shows that the images of 2-group objects
  are equivalences. `strong` turns intertwiners into pseudonatural
  transformations. `onIntertwiners` is an equivalence of categories,
  including all modifications. `recover` reads the inverse naturality
  comparison as a lineator, and `strongRecover` proves essential surjectivity.
* `linesMonoidal` embeds the scalar groupoid of homogeneous lines with
  associator `ω`. The unit comparisons use the actual unitor scalars.
  Restriction defines `scalarAction hω`, with `lineCoefficient` fixing
  the action of coefficient arrows. For the trivial cocycle, `groupAction`
  restricts further to an ordinary weak action.
* For finite `G`, `scalar_onHom` and `group_onHom` are equivalences of
  hom categories over any field. `WeakAction.Labels.lift` extends the
  lineator from homogeneous lines to the split acting category.
  `scalar_equivalent_iff` and `group_equivalent_iff` detect equivalence
  of objects. These comparisons only address weak actions obtained by
  restriction. Essential surjectivity onto arbitrary weak actions is open
  in this development.

The pseudofunctor convention follows [Elgueta, Definition 4.1](https://arxiv.org/pdf/math/0408120).
The linear category formulation uses EGNO §§2.3, 2.6, 7.4.

## Subgroup presentations

Now suppose `G` finite and `k` algebraically closed of characteristic zero.
The following declarations are in `Pointed.Rep`.

1. `simple_iff` characterizes simplicity by nonempty transitivity on
   simple classes. `induce hω H ψ hψ` takes right modules over the
   twisted subgroup algebra. `simple_induce`, `stabilizer` and `cosets`
   identify the resulting simple object, its distinguished stabilizer,
   and the labels `G/H`. `exists_induction` recovers a presentation from
   any simple basepoint.
2. `rescale` changes the cochain by a coboundary. `equivalent_iff_morita`
   tests equivalence of two specified presentations by inverse bimodules.
   `conjugate_morita_iff` says that conjugacy of subgroups is equivalent
   to the existence of *some* compatible cochain on the second subgroup
   giving a Morita equivalence. It obtains this cochain by reconstructing
   the internal end at a translated basepoint. No formula for the
   conjugation correction to a prescribed cochain is claimed.
3. `intertwiners` identifies each hom category with internal bimodules.
   `loops` and `loopsMonoidal` recover the group-theoretical tensor
   category. Its delooping `embedding` generates by 2-condensation.
   `locallyEquivalent` gives local equivalence of the comparison
   `M ↦ Hom(induce hω H ψ hψ, M)`. `reconstruction` upgrades it to a
   biequivalence assuming all 2-condensation monads in `Rep hω` split.

See [Ostrik, Example 2.1 and §3](https://arxiv.org/pdf/math/0202130#page=2)
for subgroup algebras and their tensor categories of bimodules. CatLib
uses the equation `ψ(x,y) ψ(xy,z) = ω(x,y,z) ψ(y,z) ψ(x,yz)` for the
multiplication on homogeneous basis vectors. With the inhomogeneous
differential having first factor `ψ(y,z)`, this reads `δψ = (ω|H)⁻¹`.

The [higher double](../Double.lean) takes these **left** module
bicategories at the centralizers. [Kong, Tian and Zhou, §3.1.2](https://arxiv.org/pdf/1905.04644#page=14)
use right module categories. The transgressed cocycle agrees term by
term. A comparison of the left and right module constructions would
also have to account for the order of the tensor factors.

## Dependencies and validation

```text
Basic ── Extension ── Comparison ─┐
      └─ Discrete ───────────────┼── Actions
Lines ───────────────────────────┘
Basic ── Delooping ── Pseudonatural ── Recover
Basic ── Induction ── Morita
```

`Tests/HigherRep.lean` checks the public constructions and their axiom
dependencies. Its final example deduces conjugacy directly from an
equivalence of the two restricted scalar 2-group actions.
