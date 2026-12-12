# Rigidity and extensions of scalar pointed models

Import `CatLib.TwoCategory.Structural.Rigidity.Specialization` and
`CatLib.TwoCategory.Structural.Rigidity.Wreath`. The namespace is
`CatLib.TwoCategory.Structural.Rigidity`. Standalone examples and axiom
audits live in [Tests/HigherRigidity.lean](../../../../Tests/HigherRigidity.lean).

## Objects and equivalences

The [pointed skeleton](../../Pointed/Pentagon/README.md) has one vertex
per degree, a unique 1-cell between equal degrees and a commutative
group of scalar 2-automorphisms. A `Model G A` supplies a normalized
pentagon modification on the tensor pseudofunctor. A `Gauge M N i`
lifts a degree homomorphism `i` by an invertible comparison modification
with all four-face and unit equations. A `Change` is a compatible
unital modification of tensorators. The convention for a map with
comparison cochain `j` is `π = i*ρ · δj`.

The rank calculation uses actual components and simple loop classes of
the graded 2-vector space bicategory. The equivalences counted here are
scalar-preserving monoidal biequivalences of the invertible skeleton.
The package does not construct a twisted tensor on its entire additive
and condensation completion. The rigidity results concern variations
of the pentagonator and comparison modifications with those lower
operations fixed.

## Classification and rank

* [Torsion](Torsion.lean) proves `π ^ |G| = δ(fourNorm π)` by multiplying
  the coherence law over the last variable. Choosing unital roots gives
  a normalized representative with values in the group-order roots of
  unity. `CatLib.finite_four_cohomology` proves finiteness of ordinary
  fourth cohomology with coefficients in the units of any algebraically
  closed field for finite G.
* [Rank](Rank.lean) computes `|π₀| · rk(Ω) = |G|` in
  `Presentation.rank_eq`. For each rank, `exists_code` transports the
  group law to a common label set and builds a monoidal biequivalence
  with a finite table model. `finite_bounded_rank` counts classes for
  all ranks up through a bound, allowing all grading groups in a fixed
  universe. The finite catalogue is noncomputable and contains duplicates.
* [Choices](Choices.lean) proves `finite_maps` by taking ratios of
  comparisons and applying the classification by third cohomology.
  A degree map whose obstruction fails contributes an empty fibre.

The rank convention and general questions come from Décoppet et al.,
[The Classification of Fusion 2-Categories](https://arxiv.org/abs/2411.05907),
Definition 4.11 and Corollaries 4.12–4.13. These proofs treat the scalar
pointed case. The finite table argument works in positive characteristic
as well.

## Lifting and formal rigidity

[Lifting](Lifting.lean) assumes a surjection of coefficient groups and
unique lifting of prescribed roots of degree `|G|`. It lifts the entire
pentagon modification, compares equal reductions by an identity-degree
gauge reducing to one, and lifts a specified gauge along its original
homomorphism. [Choices](Choices.lean) lifts specified changes and gives
bijections on gauge and map classes.

[Formal](Formal.lean) uses Hensel's lemma when the group order is
invertible in the residue field. In characteristic zero,
`formal_rigidity` constructs a monoidal biequivalence from any model
over the units of `k⟦X⟧` to its constant specialization, reducing to the
identity at `X = 0`. With source and target fixed,
`formal_map_rigidity` does the same for two comparisons with equal
specialization. These results require no algebraic closure.

## Extending a neutral twist

Fix a group inclusion `i : G →* H` and a model M on G.

1. [Restriction](Restriction.lean) constructs the additive restriction
   map on fourth cohomology and defines the obstruction as the image of
   `[M]` in its cokernel. A retraction onto G kills the obstruction.
2. [Extension](Extension.lean) proves `extension_iff` by extending an
   inverse comparison cochain using a set-theoretic left inverse to i.
   Vanishing gives literal agreement of the ambient pentagonator with
   M on all neutral quadruples. `extensionClasses` identifies extensions
   modulo ambient identity-degree gauges with the restriction fibre.
   A choice of extension identifies that fibre with the kernel.
3. [Marked](Marked.lean) retains the chosen monoidal comparison on G.
   An ambient identity-degree equivalence must match the two inclusions
   up to a unital change. `Marked.card_marked_le` bounds the number of
   classes by `|H⁴(H,kˣ)| · |H³(G,kˣ)|` for finite groups and algebraically
   closed k. [Specialization](Specialization.lean) preserves and detects
   the vanishing of the obstruction. `Marked.formal` gives a bijection
   on marked classes in characteristic zero.
4. [Graded](Graded.lean) treats a fixed exact group sequence
   `G → H → Q`. Each sector embeds locally by equivalences of hom
   categories and is biequivalent to the neutral scalar bicategory.
   Every vertex of degree `qr` factors as a tensor in degrees q and r.
   `Sequence.rank` computes the rank multiplier `|Q|`.
5. [Conjugacy](Conjugacy.lean) constructs a comparison between conjugate
   restrictions by alternating insertion of the conjugating element.
   [Wreath](Wreath.lean) detects a nonzero obstruction using this
   comparison. On two copies of the Klein group put the binary cup
   product on the first copy only. It cannot extend across the swap
   action of the order-two group. The ambient group has order 32.

For the broader questions of graded extension theory see Décoppet,
[Extension Theory and Fermionic Strongly Fusion 2-Categories](https://arxiv.org/abs/2403.03211),
§3. Here the exact sequence of groups is fixed. The cokernel obstruction
concerns extending one scalar twist across that sequence. The general
classification via the Brauer–Picard higher group remains outside this
model.
