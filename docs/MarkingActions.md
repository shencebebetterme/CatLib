# Markings, lifts and choices of tensor structure

A fusion table $t$ specifies the multiplicities of simple summands. A marking
$\ell$ numbers the simple classes of a realization by the labels of $t$.
Which changes of numbering come from tensor autoequivalences? What happens to
the choices of braiding or ribbon when we forget that numbering?

The [result reader](../results/OcneanuFiniteness.lean) lists the main declarations.
The [regression tests](../Tests/MarkingFibers.lean) apply them at arbitrary rank.
The categorical statements below use an algebraically closed field $k$. The
last two sections identify where characteristic zero enters.

## Changing a marking

Let $G$ be the permutation group preserving the table. CatLib uses the
[left action](../CatLib/FusionCategory/Grothendieck/MarkingAction.lean)
$\sigma\cdot\ell=\ell\circ\sigma^{-1}$. Thus `P.Carries Q σ` requires a
$k$-linear tensor equivalence sending the simple numbered $i$ in $P$ to
the simple numbered $\sigma(i)$ in $Q$, up to isomorphism.

Forgetting the marking identifies exactly the classes in a common orbit.
Write $H_P$ for the [image on labels](../CatLib/FusionCategory/Grothendieck/MarkingStabilizer.lean)
of tensor autoequivalences of $P$ up to monoidal natural isomorphism.
This image is the stabilizer of the marked class. The kernel of the label
homomorphism consists of classes fixing every simple class. A choice
of $P$ identifies the markings over its tensor class with $G/H_P$.
This finite fiber requires no finiteness hypothesis on the set of tensor classes.
An [equivalence carrying $\sigma$](../CatLib/FusionCategory/Grothendieck/MarkingTransport.lean)
gives $H_Q=\sigma H_P\sigma^{-1}$ even across different object or morphism universes.

The [invariant criteria](../CatLib/FusionCategory/Grothendieck/MarkingInvariant.lean)
apply in both directions.

- A complete tensor invariant also distinguishes marked classes exactly when
  every realization has $H_P=G$. This is `ClassifiedBy.withMarkings_iff`.
- Given a complete marked invariant $I$, a prescribed permutation $\sigma$
  lifts between $P$ and $Q$ exactly when $I(\sigma\cdot P)=I(Q)$.
  For unmarked equivalence one can use any $\sigma$ satisfying this equation.

## Fixing two images

Let $X$ be the marked classes with extra structure and $U$ the marked
classes after forgetting that structure. Write $d$ for the equivariant map
from $X$ to $U$. It induces a map $\bar d$ on orbit spaces. If $u\in U$,
the [fiber theorem](../CatLib/GroupTheory/OrbitFiber.lean) gives

$$
d^{-1}(u)/G_u \;\simeq\; \bar d^{-1}([u]).
$$

Only the stabilizer $G_u$ acts on this fiber. To see surjectivity, take
any representative $x$ of a class on the right and move $d(x)$ to $u$ by
a group element. Any group element relating two lifts over $u$ must fix $u$.
Both sides may be empty. For a given $x$ over $u$, the lifts over $u$
with the same unmarked class as $x$ form the coset space $G_u/G_x$.
The argument works for arbitrary groups and uses no normality assumption.

The [forgetful squares](../CatLib/FusionCategory/Grothendieck/MarkingSquares.lean)
cover forgetting the braiding, forgetting the twist and forgetting both.
Their [orbit equivalences](../CatLib/FusionCategory/Grothendieck/MarkedChoices.lean)
recover the choices on a fixed category modulo autoequivalence.

## Fixing the braiding

For a marked braided realization $P$, `P.ribbonFiberEquiv` identifies the
marked fiber with the actual ribbon structures on $P$. Pullback along a
marked braided equivalence supplies a representative on $P$. Equality
follows because the twist scalars on all simples determine the twist.
After forgetting the marking, two ribbons agree up to braided autoequivalence
exactly when a permutation in the braided image on labels matches their twist
scalars. These statements also hold for degenerate braidings.

Over a Müger nondegenerate braided category the
[marked modular fiber](../CatLib/FusionCategory/Grothendieck/ModularFiber.lean)
corresponds to ribbons with invertible $S$. In characteristic zero all ribbons
on that category qualify. The unmarked fiber then agrees with all ribbons
modulo braided autoequivalence. This gives a way to
[reuse a computation of ribbon choices](../CatLib/Classification/RankFour/FibonacciTimesC2Choices.lean)
without assuming that any ribbon exists.

## Two indices for a modular ribbon

Now assume characteristic zero and fix a ribbon $r$ with invertible $S$.
Inside $G$ let $B$ be the image of the braided autoequivalences and let $D$
consist of permutations preserving the unit, the unnormalized $S$-matrix
and the twists. The [image of ribbon autoequivalences](../CatLib/FusionCategory/Grothendieck/MarkingData.lean)
is $B\cap D$. The [two index formulas](../CatLib/FusionCategory/Grothendieck/ModularChoices.lean)
distinguish two questions.

- $[B:B\cap D]$ is the size of the orbit of $r$ under braided
  autoequivalences. Every braided autoequivalence fixes $r$ exactly when
  $B\le D$.
- $[D:B\cap D]$ is the index of liftable data symmetries among all data
  symmetries. Every data symmetry lifts exactly when $D\le B$.

Thus $B=D$ requires both properties. The action of autoequivalences on
simples may have a kernel throughout.
