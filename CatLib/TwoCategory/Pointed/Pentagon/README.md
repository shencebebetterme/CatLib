# Pointed scalar skeletons

Import `CatLib.TwoCategory.Pointed.Pentagon.Lift` and
`CatLib.TwoCategory.Pointed.Pentagon.Fibres`. All declarations here live
in `CatLib.TwoCategory.Pointed.Pentagon`.

## The model

`Vertex G A` is a strict 2-groupoid. Objects carry degrees in a group
`G`. There is one 1-cell between equal degrees and none otherwise.
The 2-automorphisms of each 1-cell are the elements of the abelian group
`A`, with trivial action by the degrees. For a field `k`, take `A = kˣ`.
`gray` multiplies both degrees and scalars. `tensor_inverse` supplies
equivalences to the unit on both sides.

`Model G A` adds an invertible modification between the two-step and
three-step reassociations. `Model.twist h n` constructs it from a
four-cochain `π` with `h : IsFourCocycle π` and `n : Normalized π`.
`coherent_iff` evaluates the two five-object pastings of whiskered
faces. Their equality is precisely the four-cocycle identity.
`unital_iff` identifies the four degenerate faces with normalization.

## Proof dependencies

| Modules | Result |
| --- | --- |
| `Skeleton → Tensor` | Bicategory, tensor pseudofunctor, associator and both pentagon paths |
| `Normalization → Coherence`, using `Tensor` | Every fourth cohomology class has a normalized representative, and every coherent unital modification is recovered from its scalar components |
| `Comparison → Gauge → Classification` | The monoidal comparison square is equivalent to the four-coboundary equation. Composition and inversion are defined on the comparison data |
| `Uniqueness → Lift` | A normal scalar-preserving pseudofunctor is determined by its degree map, and any tensorator for it is unique. A raw comparison cochain gives a biequivalence after explicit unit correction |
| `Subgroup → Inclusion`, using `Classification` | `Trivialization.inclusionEquiv` identifies normalized subgroup cochains with coherent lifts of the untwisted subgroup inclusion |
| `Change → Fibres`, using `Inclusion` | `liftClasses` and `subgroupClasses` classify choices of lift modulo compatible tensorator modifications |

## Classification and scope

The comparison convention for a homomorphism `f : G →* H` is
`π a b c d = ρ (f a) (f b) (f c) (f d) * fourCoboundary j a b c d`.
`classification_cochains` works in independent universes.
`classification` uses ordinary group cohomology with the group and
coefficients in a common universe. The criterion is a group isomorphism
matching the two classes by pullback. With degrees fixed,
`gaugeClasses` identifies the quotient with `H⁴(G,A)`.

For a subgroup `S`, the homogeneous multiplication associator has
scalar `j` and satisfies `δj = π|S`. The inclusion uses the inverse
comparison. Its obstruction is the restricted class by `inclusion_iff`.
If a lift exists, choosing one identifies the classes of lifts with
`H³(S,A)`. The client tests transfer the Klein four calculation to an
inequivalence of skeletons and a criterion for lifting subgroup inclusions.

In the boundary convention of [Wang, Li, Hu and Wan, equation (3.11)](https://arxiv.org/pdf/1807.11083#page=12),
`π|S · δα = 1`. Thus their boundary factor uses `α = j⁻¹`.
[StateSum.subgroup_cancellation](../../StateSum/Pointed/Defect.lean)
applies this inverse to the signed list of boundary tetrahedra.

The model retains invertible scalars and homogeneous labels. Theorems
here concern normal, strictly unital maps preserving those scalars.
The additive completion, an algebra on the direct sum of subgroup
labels, and Morita equivalence of the completed fusion 2-categories
are outside the scope of this calculation. The convention follows
[Décoppet and Yu, p. 9 and §3.4](https://arxiv.org/abs/2306.08117).
Their Proposition 3.4.1 also concerns Morita equivalence in the
completed setting.
