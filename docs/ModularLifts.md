# Recognizing modular data and lifting their symmetries

The [Lean result index](../results/ModularData.lean) lists the statements.
Unless stated otherwise, $k$ is algebraically closed. Recognition requires no specified
pivot. Raw matrices and ribbon comparisons admit positive characteristic.
A bundled `ModularDatum` includes a free integral basis of the ring of
normalized rows. Its vacuum basis vector is the constant function $1$,
so [the field has characteristic zero](../CatLib/Modular/DatumCharacteristic.lean).
The lifting tests also work when the Hopf-link matrix is singular.

## Recognition inside a braided category

Fix the label bijection $e:I\longrightarrow\operatorname{Irr}(C)$, and
write $X_i$ for the chosen representative. CatLib uses the positive
Hopf link, its unnormalized matrix $S$, and the inverse twist in $T$.
Set $\theta_i=T_i^{-1}$. For a bundled `ModularDatum` with vacuum $u$,
[`categorification_iff_channels`](../CatLib/Modular/MarkingConditions.lean)
says that exactly three tests are needed.

1. The integer coefficients $N_{ij}^l$ agree with the dimensions of
   $\operatorname{Hom}(X_l,X_i\otimes X_j)$. This reconstructs the
   based-ring identification, including its unit and its duality.
2. Double braiding acts on every map in that space by
   $\theta_l/(\theta_i\theta_j)$. Testing a basis suffices by
   [`matchesMonodromy_iff_basis`](../CatLib/TensorCategory/Ribbon/ChannelRecognition.lean).
3. Multiplying the closed crossing of $X_i$ with its chosen right dual
   by $\theta_i$ gives $S_{ui}\operatorname{id}_{\mathbf 1}$.

The second test specifies the full operator even when fusion multiplicities
exceed one. The third fixes the dimension vector. Balancing then recovers
every entry of $S$. The equivalence `markingEquiv` recovers the complete
categorification, with a unique ribbon and marking for each successful
numbering.

For raw matrices one also checks that $S$ is invertible, every $T_i$
is nonzero, $e(u)$ is the unit and $\theta$ is invariant under duality.
Use the last two tests above and the numerical identity
$$
  \theta_i\theta_j S_{ij}=\sum_l N_{ij}^l\theta_l S_{ul}
$$
with the actual fusion multiplicities of $C$.
[`matrices_iff_channels`](../CatLib/Modular/JointChannels.lean) gives the
fixed-category statement. The existential version
`jointRealizable_iff_channels` ranges over braided fusion categories
and numberings.

## Recognition by matrix equations

For an abstract datum $D$ the [single-ideal criterion](../CatLib/Modular/DatumIdeal.lean)
`realizable_iff_proper` says
$$
   D\text{ has a categorification}\quad\Longleftrightarrow\quad
   D.\mathrm{realizationIdeal}\ne (1).
$$
The integral row ring fixes the numbers of slots $N_{ij}^l$, their
vacuum label and the duality $i\mapsto i^*$. Balancing and invariance
of $\theta$ under duality follow from the datum. No category, braiding,
equivalence or choice of pivotal structure is required as input.

For each ordered triple use $N_{ij}^l$ slots for the copies of $l$ in
$i\otimes j$. The [polynomial ideal](../CatLib/FusionCategory/Deformation/ModularAlgebra.lean)
uses four finite families of variables. The recoupling matrices $F$
and their inverses $G$ carry the support, inverse, triangle and pentagon
equations. Crossing matrices $R$ and their inverses satisfy both inverse
equations and both hexagons for that same associator. In the row convention
for incoming slots, impose
$$
   \theta_i\theta_j R_{ij}^l R_{ji}^l = \theta_l\,\mathrm{id},
   \qquad
   \theta_i R_{i i^*}^u =
      S_{ui}\, F_{i,i^*,i}^{i}[u,u].
$$
The second equation uses the unique vacuum slots. The crossing there
is invertible, so this equation forces the vacuum associator entry to
be a unit. The [vacuum contraction](../CatLib/FusionCategory/FusionMultiplicity/VacuumContraction.lean)
then gives the other snake identity. No additional choice of duality
maps is needed among the variables.

[Extraction](../CatLib/FusionCategory/FusionMultiplicity/BraidedRecognition.lean)
keeps each simple label when passing to graded vector spaces. Conversely,
the same matrices define the tensor product, associator, duals and
[braiding](../CatLib/FusionCategory/FusionMultiplicity/BraidingReconstruction.lean)
on this model. The two displayed equations recover the prescribed
monodromy and dimensions. Algebraic closedness identifies existence of
a solution with properness of the finitely generated ideal. This is an
existence theorem. It neither computes a Gröbner basis nor identifies
solutions modulo changes of bases.

There are two versions for data given without an integral row ring.

* For fixed slot counts and duality, [`realizesMatrices_iff_proper`](../CatLib/Modular/FixedMultiplicity.lean)
  tests dual invariance, balancing and one proper ideal. Here $S$ may
  be singular and $\theta$ is the vector of twist units.
* For a pair of raw matrices, [`jointRealizable_iff_proper`](../CatLib/Modular/JointIdeal.lean)
  checks invertibility of $S$ and nonvanishing of $T_i$. It then asks
  for finite slot rules with the specified vacuum and an involution with
  a single vacuum channel for each dual pair, satisfying the fixed-slot
  criterion for $\theta_i=T_i^{-1}$. This works over algebraically closed
  fields of any characteristic. The multiplicities have no prescribed
  upper bound, so this statement supplies no finite search bound over
  the possible integer products.

Both `*_iff_proper_reindex` theorems allow labels in an arbitrary universe
by taking any numbering in the universe of the field.
For both kinds of input the [universe comparison](../CatLib/Modular/RealizationUniverses.lean)
allows any object universe. For a realizable input, the requested Hom
universe is possible exactly when it contains a copy of the field. Necessity
follows by considering endomorphisms of the tensor unit.

### Which parts work over an arbitrary field?

On a **fixed rigid model** with a specified braiding and its crossing
matrices, [`RigidForm.existsUnique_ribbon_iff`](../CatLib/FusionCategory/FusionMultiplicity/RibbonLabels.lean)
tests dual invariance and the two displayed equations over any field.
A passing test gives a unique ribbon with the specified twists and dimensions
on that model. It does not assert uniqueness of the model.

For **prescribed slots, duality, twists and dimensions** over a field $k$,
fix an algebraically closed extension $K$. The
[finite extension criterion](../CatLib/FusionCategory/Deformation/FiniteSymbols.lean)
identifies properness of the ideal over $k$ with the existence of rigid
and braided symbols satisfying the monodromy and dimension equations
over some finite intermediate extension of $k$ in $K$. The symbols
need not be defined over $k$ itself.

## Comparing two realizations

Consider a bijection of simple classes preserving the unit, Hopf links
and twists. The bijection determines an underlying $k$-linear equivalence
$F:C\longrightarrow D$ up to natural isomorphism. Only linearity is
needed in choosing it. [`lifts_iff_zero`](../CatLib/Modular/LiftEquations.lean)
asks for a simultaneous solution in a finite-dimensional space of pairs
of natural transformations
$$
 t_{X,Y}:FX\otimes FY\longrightarrow F(X\otimes Y),\qquad
 a_{X,Y}:F(X\otimes Y)\longrightarrow FX\otimes FY.
$$
The two products of $t$ and $a$ must be the respective identities.
The associativity diagram for $t$ is quadratic and the crossing equation
$F(c_{X,Y})t_{X,Y}=t_{Y,X}c_{FX,FY}$ is linear. The unit comparison
is recovered from associativity, invertibility and the image of the unit.
The specified scalar twists ensure that this braided lift is ribbon.

The [equation ideal](../CatLib/AlgebraicGeometry/EquationIdeal.lean)
is generated in the algebra of polynomial functions on this vector space by all
linear functionals applied to the defects. The unknown space is finite-dimensional even for an additive functor from a multifusion category to a
Hom-finite linear monoidal target with bilinear tensor product. Simple pairs suffice
to test both inverse identities and the crossing. Simple triples suffice
to test associativity. [Restriction to those components](../CatLib/FusionCategory/Deformation/SimpleTensoratorEquations.lean)
preserves the whole ideal. In the split case with abelian target, specifying
the two maps independently for every simple pair determines the natural
transformations uniquely. The [coordinate tests](../CatLib/Modular/LiftCoordinates.lean)
`lifts_iff_on_simples` and `lifts_iff_coordinates` use these parameters
and, for the latter, a finite basis of the space of tests.
Over an algebraically closed field the ideal is proper if and only if
there is a simultaneous zero. The theorem `lifts_iff_proper` works for
any linear model of the prescribed bijection, and `lifts_iff_liftIdeal`
uses a chosen model. These are exact mathematical criteria. They do not
supply an implementation of polynomial elimination.

The [table criteria](../CatLib/FusionCategory/Grothendieck/MarkingEquations.lean)
use the same variables throughout. For tensor equivalence omit the
crossing equation. For braided equivalence impose it. For ribbon
equivalence require the twists to match too. Forgetting the marking
amounts to allowing any automorphism of the table.

A mismatch in any integer fusion multiplicity forces the unit ideal for
a raw scalar comparison. For a bundled datum a matrix symmetry fixes
the vacuum and preserves $S,T$. The inverse Verlinde formula then forces
it to preserve all the integral coefficients. The full symmetry group
acts freely and transitively on the markings of a fixed realized ribbon.
For two categorifications $Q,R$ of the same datum, if $\sigma$ lifts from $Q$ to $R$,
then the successful permutations are precisely $H_R\sigma$, where
$H_R$ is the image of the ribbon autoequivalences of $R$ on the labels.
See [`proper_iff_coset`](../CatLib/Modular/DatumLifts.lean).

## The ambiguity of a lift

[`solutionEquiv`](../CatLib/Modular/LiftClasses.lean) identifies lift
classes with solutions modulo changes of basis by invertible natural
endomorphisms of $F$. For two solutions, the existence of such an
endomorphism has its own polynomial ideal, using an endomorphism and its
inverse as unknowns. The properness test is `classOfSolution_eq_iff_proper`.

If one lift exists, postcomposition makes its fiber a torsor for the
group $K_D$ of braided autoequivalence classes of $D$ that fix every
simple class. Such autoequivalences preserve every ribbon structure on
$D$. Thus the kernel of the map to data symmetries is independent of the
chosen ribbon up to canonical isomorphism. One can compute the kernel
using tensorators on the identity functor alone. In characteristic zero,
the lift classes are finite. See [`LiftFiber`](../CatLib/Modular/LiftFiber.lean).

## Coherent actions on a fixed category

Let $\rho:G\to\operatorname{Aut}(S,T)$ be a homomorphism to the group
of unit-preserving data symmetries of a ribbon $r$ on $C$.
Write $p$ for the homomorphism from ribbon autoequivalence classes to
these symmetries, $K=\ker p$ and
$A=\operatorname{Aut}_{\otimes}(\operatorname{Id}_C)$.
The cohomology statements take $G$ in the maximum of the object and
morphism universes of $C$.

1. **Pointwise lifting.** Every permutation $\rho(g)$ must have proper
   lifting ideal. This makes the pullback of $p$ along $\rho$ an
   extension of $G$ by $K$.
2. **Multiplication on classes.** A class lift is a splitting of that
   extension. The [correction equations](../CatLib/Modular/ActionClasses.lean)
   work for nonabelian $K$. For abelian $K$ the equivalent condition
   is vanishing of the extension class in $H^2(G,K)$.
3. **Coherence.** The pointwise permutations already determine the action
   on $A$. Each splitting has an obstruction in the same $H^3(G,A)$,
   pulled back from the universal third class of braided
   autoequivalences. It is unchanged by simultaneous conjugation by
   $K$. A coherent lift exists exactly when zero lies in the image of
   [`obstructionMap`](../CatLib/Modular/ActionObstruction.lean).
   Given a base splitting, nonabelian $H^1(G,K)$ for its conjugation
   action parametrizes the splittings modulo that conjugation.

One can test the first two stages [using tensorators directly](../CatLib/Modular/ActionEquations.lean).
Choose a solution $x_g$ of the lifting equations for each $g$. Compare
the composite for $g,h$ with $x_{gh}$ using the gauge ideal. Its
properness means that the two choices are isomorphic. The same family
must work for every pair. For a generating set $S$ of $G$, checking
the pointwise lifting ideals on $S$ suffices. Once the family is chosen
one need only test products with $g\in S\cup\{1\}$ and $h\in G$.
Two passing families give the same splitting exactly when their
pointwise gauge ideals are proper. The third obstruction has to vanish
for one of the resulting splittings.

For the isomorphism classes of *actual actions on the fixed category*,
retain each individual splitting with vanishing third obstruction.
Isomorphisms are monoidal natural isomorphisms on the components that
commute with multiplication. They preserve the splitting. The fiber over
each such splitting is a torsor for $H^2(G,A)$. Choosing one origin in
each fiber gives [`coherentClassesEquiv`](../CatLib/Modular/CoherentFibers.lean).
Changing origins translates the coordinates as in `actionCoordinates_add`.

For finite $G$ with order coprime to both $|K|$ and $|A|$,
[`actionLifts_iff_pointwise_of_coprime`](../CatLib/Modular/ActionCoprime.lean)
reduces coherence and multiplicativity together to pointwise properness.
Coprimality with $|A|$ alone gives a unique coherent lifting class over
each splitting. It leaves the splitting problem open.
