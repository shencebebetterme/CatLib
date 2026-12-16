# Higher traces and the Douglas–Reutter state sum

[Audit](README.md) · [Pivotal calculus](../StateSum/Pivotal/README.md) · [10j guide](../StateSum/TenJ/README.md) · [Pointed case](Pointed.md)

## Which axioms are available?

[Douglas–Reutter, Definitions 2.2.1–4](https://arxiv.org/pdf/1812.11933#page=47) give a hierarchy. The Lean inputs isolate the assumptions needed for particular calculations.

* [`Planar`](../StateSum/Pivotal/Planar.lean) gives every 1-cell an ambidextrous adjoint. Its rotation law identifies the two ways of taking mates. [`Compatible`](../StateSum/Pivotal/Composition.lean) compares adjoints for identities, reversal and composition by isomorphisms. The paper requires a strict involutive duality with coherent cups and caps.
* [`Surface`](../StateSum/Pivotal/Surface.lean) adds preservation under tensoring, one object dual and dual pairs in both orders. With finite semisimplicity, a simple tensor unit and linear tensoring, [`Surface.isFusion`](../StateSum/TenJ/Closure.lean) proves `Gray.IsFusion`. The structure omits parts of [Definition 2.2.4](https://arxiv.org/pdf/1812.11933#page=50), including swallowtails, compatibility of folds and cusps with adjunction, and the surface ribbon equation.
* [Definition 2.3.2](https://arxiv.org/pdf/1812.11933#page=55) starts with a **pivotal** 2-category. `Surface.Spherical` expresses the trace test on that definition's identity strands. A proof of this predicate alone supplies no missing pivotal laws.

## Which closures agree?

For an endomorphism of a 1-cell $f:X\to Y$, one can close at $X$ or $Y$ and view the front or back. The paper's [Proposition 2.2.9 and Definitions 2.2.10–2.3.1](https://arxiv.org/pdf/1812.11933#page=53) compare cuts for a fixed side in the pivotal setting. Sphericality compares sides.

| Lean predicate | Exact comparison |
| --- | --- |
| `S.Spherical` | Front and back at the source agree for every 2-endomorphism of every identity 1-cell. `S.spherical_iff` extends this to every strand. |
| `S.CutIndependent` | The two front evaluations agree and the two back evaluations agree, on every strand. |
| `S.FourClosures` | All four evaluations agree. [`fourClosures_iff_spherical_and_cut`](../StateSum/TenJ/Closure.lean) proves equivalence to the conjunction of the preceding two predicates. |

With local finite semisimplicity, algebraic closure, a simple unit and linear tensoring, [`fourClosures_iff`](../StateSum/Pivotal/Caps.lean) reduces the last test to the identity 2-cells of simple 1-cells. [Proposition 2.2.9](../StateSum/Pivotal/SurfaceRibbon.lean) now gives the back cut equality from compatible folds, the open ribbon comparison in adjoint coordinates and coherence of the object mate. Involutive folds give the front comparison as well. The [converse](../StateSum/Pivotal/RibbonConverse.lean) works for a nonsimple unit. The two unit laws and associativity of the concrete object mate are explicit assumptions. Their derivation from the raw swallowtails and an identification with every expanded C8 pasting remain open.

[Chen's Theorem B](../StateSum/Pivotal/RibbonSpherical.lean) uses the open laws in `Surface.PivotalData`. In characteristic zero, `h.fourClosures_of_pivotal p` proves agreement of all four evaluations for a prefusion witness `h`. Given the same data except for the ribbon equation, `h.fourClosures_iff_simple_back` reduces this agreement to one equality per simple strand, between the two back cuts. [InvolutiveSurface](../StateSum/Pivotal/InvolutiveSurface.lean) builds the opposite folds when starting from one family of right dual pairs.

## What number is computed?

The [positive and negative state spaces](../StateSum/TenJ/Basic.lean) are Hom spaces in opposite directions. The positive simplex uses the order `0123⁺ 0134⁺ 1234⁺ 0124⁻ 0234⁻`. The negative simplex reverses the traversal and flips the signs. The [symbol](../StateSum/TenJ/Symbol.lean) uses the Gray interchanger. The [pairing](../StateSum/TenJ/Front.lean) is obtained from the front trace. Compare [Definitions 3.3.6–8](https://arxiv.org/pdf/1812.11933#page=64). Definition 3.3.8 refers to the back trace. [Back](../StateSum/TenJ/Back.lean) constructs the back copairing and compares the two canonical tensors under the spherical test. [RibbonPartition](../StateSum/TenJ/RibbonPartition.lean) allows these choices to vary independently at each tetrahedron and 4-simplex.

For a fixed ordered incidence array and simple representatives over an algebraically closed field of characteristic zero, [`Geometry.partition`](../StateSum/TenJ/Partition.lean) uses the three factors of [Definition 3.3.12](https://arxiv.org/pdf/1812.11933#page=68).

| Cell | Factor |
| --- | --- |
| Vertex | Inverse [global 2-category dimension](../Structural/Dimension/README.md) |
| Edge labelled $X$ | Reciprocal of the product of its sphere dimension, global dimension of its loop category and number of simple classes in its component |
| Triangle labelled $f$ | Dimension of $f$ |

The [basis expansion](../StateSum/TenJ/Expansion.lean) allows front and back at the source. [`Geometry.partition_four_closures`](../StateSum/TenJ/Closure.lean) proves the same normalized contraction for any of the four evaluations independently at each coloured simplex, given the simple identity tests. With `Surface.PivotalTraceData`, `Geometry.partition_pivotal` derives these tests and allows the cut to vary with the tetrahedron basis indices. Only finite presemisimplicity is used. The proof does not require splittings of separable monads.

[`Network.Change.frontValue`](../StateSum/TenJ/TransportInvariance.lean) proves invariance of the contraction under compatible isomorphisms of triangle labels with fixed edges. The [paper reader](../../../papers/P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/README.md) separates this from the change of edge representatives and records the precise assumptions in Appendix B.

[Theorem 3.3.13](https://arxiv.org/pdf/1812.11933#page=68) covers spherical **prefusion** input and independence of skeleton, ordering and triangulation for oriented singular PL 4-manifolds. A [`Triangulation`](../StateSum/Incidence/Complex.lean) checks ordered cells and signed tetrahedron incidences. It imposes no [vertex-link condition](https://arxiv.org/pdf/1812.11933#page=59). The categorical calculation is therefore a sum for given input. The [separate finite-group invariant](../StateSum/Pointed/Invariant.lean) descends along specified moves and changes of cocycle. Identifying its quotient with PL homeomorphism classes remains open.
