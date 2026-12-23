# Central Exact Sequences of Tensor Categories, Equivariantization and Applications

Alain Bruguières and Sonia Natale, [arXiv:1112.3135v1](https://arxiv.org/abs/1112.3135v1) · [Lean reader](Main.lean) · [axiom audit](../../Tests/CentralExactSequences.lean)

## Centrality

For a normal tensor functor F from a finite tensor category C to D, write L and R for its left and right adjoints. [The kernel lift](../../CatLib/TensorCategory/ExactSequence/Centrality/Kernel.lean) is a full tensor subcategory of the center of C which contains the canonical lift of R(1) and maps fully and essentially surjectively onto the kernel under the forgetful functor. Faithfulness is automatic. This formulation uses the image of the lift, so the choice of a presentation for the kernel does not enter the criterion.

[Theorem 3.6](../../CatLib/TensorCategory/ExactSequence/Centrality/Cocommutative.lean) identifies this condition with cocommutativity of the Hopf monad FL. It works over an arbitrary field in CatLib’s tensor category conventions and does not need dominance. The proof lifts both adjunctions to the relative center. Normality there detects the lift, and the projections of the central coalgebra test the two Hopf operators as in Lemma 3.1. Proposition 4.1 follows by comparing the adjoint crossing with the given braiding.

## The induced group scheme in Theorem 3.5

[Commutative](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Commutative.lean) proves that the actual coend Hopf algebra H of the kernel fiber functor is commutative whenever the sequence is central. A lift of the flip suffices to commute arbitrary matrix coefficients. No splitting or characteristic assumption enters this argument.

[Coordinates](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Coordinates.lean) identifies the coefficient of a row and a column with the row pulled back along the adjoint of the column. In these coordinates H is the space of maps from T(1) to the unit. [Multiplication](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Multiplication.lean) proves that its multiplication and unit are convolution and the opmonoidal counit. [Coproduct](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Coproduct.lean) computes the coproduct from monad multiplication using a single resolution of T(1) by copies of the unit. Its counit is evaluation on the monad unit.

## Equivariantization in regular coordinates

[Criterion](../../CatLib/TensorCategory/SchemeAction/Criterion.lean) proves the equivalence of Theorem 3.5 in the regular-object presentation over any field. It uses the original normal dominant functor and its adjunctions. The source lives in the universe one step above the field with morphisms in the field universe. The target has the same morphism universe. The theorem `central_perfect` expresses the criterion as centrality and left exactness of the left adjoint.

* [Functions](../../CatLib/TensorCategory/SchemeAction/Functions.lean) makes H act on the functor T. Its multiplication intertwines the coproduct on H. Evaluation on the tensor unit identifies H with the dual of T(1). The two tensor compatibility diagrams recover cocommutativity.
* [Coinduction](../../CatLib/TensorCategory/SchemeAction/Coinduction.lean) uses fusion to prove that maps into T²X correspond to families of maps into TX with one free H-coordinate. The monad unit exhibits X as the fiber at the identity. [Diagonal](../../CatLib/TensorCategory/SchemeAction/Diagonal.lean) proves that T(X ⊗ Y) is the equalizer of the two H-actions on TX ⊗ TY.
* [Construction](../../CatLib/TensorCategory/SchemeAction/Construction.lean) uses the actual induced Hopf algebra, and the linear monoidal comparison identifies the source over the target with algebras for T. [Transport](../../CatLib/TensorCategory/SchemeAction/Transport.lean) works with any monoidal equivalence over the target.

### From regular coordinates to all finite parameters

For a finite H-module of covectors V, [Points](../../CatLib/TensorCategory/SchemeAction/Modules/Points.lean) represents H-linear families from V into T(X) by a kernel. Maps of covector spaces act by precomposition. [ActionProduct](../../CatLib/TensorCategory/SchemeAction/Modules/ActionProduct.lean) uses Hopf cancellation and the composition property of the regular family to identify two successive actions with the action of the tensor product. [Action](../../CatLib/TensorCategory/SchemeAction/Modules/Action.lean) checks the pentagon, triangles and naturality, giving a monoidal left action of the opposite category of finite H-modules.

[Equivariance](../../CatLib/TensorCategory/SchemeAction/Modules/Equivariance.lean) spells out the naturality, unit and product equations of §3.2. Every equivariant family is obtained by evaluating on a covector and then applying one map T(X) → X. [Algebras](../../CatLib/TensorCategory/SchemeAction/Modules/Algebras.lean) proves this map is a monad action, checks the two constructions are inverse and identifies the morphism equations on the same underlying maps.

### Ordinary H-modules

[Monoidal transposition](../../CatLib/HopfAlgebra/FiniteModuleRep/TransposeMonoidal.lean) identifies the covector presentation with ordinary finite H-modules over the commutative coordinate algebra H. Transposition uses the identity of H. [Linear](../../CatLib/TensorCategory/SchemeAction/Modules/Linear.lean) gives the resulting action on D, linear and exact separately in both variables. The key adjunction pairs the parameter functor with [the representation on Hom(Y,TX)](../../CatLib/TensorCategory/SchemeAction/Modules/Coefficients.lean). Rigidity gives right exactness.

[Diagrams](../../CatLib/TensorCategory/SchemeAction/Modules/Diagrams.lean) uses the underlying vector-space dual of each parameter, with the actual module action associator and unitor. [Trivializing](../../CatLib/TensorCategory/SchemeAction/Modules/Trivializing.lean) takes the dual of the regular module with its evaluation at 1, recovering T. [Equivariantization](../../CatLib/TensorCategory/SchemeAction/Modules/Equivariantization.lean) gives a bijection on objects and equality of the conditions on underlying morphisms. These statements use the same field and Hom universe and assume that D is finite abelian.

### Tensor and unit comparisons

[Box](../../CatLib/TensorCategory/SchemeAction/Modules/Box.lean) evaluates the exterior action after tensoring in D. It represents families indexed by arbitrary modules of covectors over H ⊗ H. On external parameters it is the tensor product of the two actions. On the diagonal, where H ⊗ H acts by multiplication, [the equalizer argument](../../CatLib/TensorCategory/SchemeAction/Modules/Diagonal.lean) identifies it with the single action on X ⊗ Y. The two comparison isomorphisms are characterized by evaluation on all covectors. [TrivialUnit](../../CatLib/TensorCategory/SchemeAction/Modules/TrivialUnit.lean) gives the corresponding universal property on the unit.

[Compatibility](../../CatLib/TensorCategory/SchemeAction/Modules/Compatibility.lean) checks naturality and the unit and product diagrams after evaluation on arbitrary functionals. The product diagram evaluates the inner parameter first and then applies monad multiplication in each tensor factor. The equivariant tensor and unit maps are exactly those of the Eilenberg–Moore tensor structure. This presentation uses the representing properties on pairs in D.

### Theorem 3.5 in both presentations

[ByModules and module_criterion](../../CatLib/TensorCategory/SchemeAction/Recognition/Criterion.lean) use finite tensor categories over an arbitrary field. A lift equips each F(X) with a family indexed by all finite H-modules and functionals on their underlying spaces. It acts on maps by F. We take the comparison over D in this form, transporting structures across the underlying isomorphism if necessary. [Coherence](../../CatLib/TensorCategory/SchemeAction/Recognition/Coherence.lean) expresses the tensor comparison by the universal property on pairs explained above. This uses only H-modules, so it also applies to nonreduced group schemes. The proofs use the functional presentation of the Deligne product constraints.

* For an **independently given action**, [Algebra](../../CatLib/TensorCategory/SchemeAction/Recognition/Algebra.lean) makes the cofree module into the trivializing algebra. [Datum](../../CatLib/TensorCategory/SchemeAction/Recognition/Datum.lean) identifies the equivariant objects and morphisms with the algebras for its action. [AllMaps](../../CatLib/TensorCategory/SchemeAction/Recognition/AllMaps.lean) checks that the cofree test detects equivariance of the tensor and unit maps on every parameter.
* [Necessity](../../CatLib/TensorCategory/SchemeAction/Recognition/Necessity.lean) gives a stronger implication. The unit comparison supplies all functionals on the action at 1, and the two coordinate actions agree along the tensor diagonal. These tests alone force cocommutativity. Exactness follows from the two adjoints to the action of the cofree module.
* In the other direction, [Recovery](../../CatLib/TensorCategory/SchemeAction/Recognition/Recovery.lean) identifies the action monad with the original monad. [AllParameters](../../CatLib/TensorCategory/SchemeAction/Recognition/AllParameters.lean) verifies coherence and [Sufficiency](../../CatLib/TensorCategory/SchemeAction/Recognition/Sufficiency.lean) constructs the comparison on the original F.
* [Central](../../CatLib/TensorCategory/SchemeAction/Recognition/Central.lean) combines normality and dominance with the adjoint exactness results of papers 25 and 35. For finite tensor categories the criterion reduces to centrality, or equivalently to normality of the functor from the center to the relative center. The last formulation needs no chosen adjoints.

### Recovery of the given group scheme

Starting with the action and equivariant lift in `ByModules`, [normality and dominance](../../CatLib/TensorCategory/SchemeAction/Recognition/Normal.lean) follow from the free equivariant object. For any exact sequence with this quotient functor, [Tests.coordinates](../../CatLib/TensorCategory/SchemeAction/Recognition/CoordinateCoalgebra.lean) identifies the original coordinate bialgebra with the coend of the kernel. Evaluating the action on the unit gives the linear equivalence. The tensor comparison recovers multiplication. Evaluating the monad multiplication on two cofree modules recovers the coproduct. The argument works over an arbitrary field.

## Equivariantization by a finite group

[Theorem 3.5, finite group case](../../CatLib/TensorCategory/ExactSequence/Centrality/Equivariant.lean) assumes an algebraically closed field of characteristic zero and a normal dominant tensor functor. Source and target have the same morphism universe. Semisimplicity is unnecessary. The comparison uses linear strong monoidal equivalences from C and D to Eᴳ and E, with a monoidal isomorphism of the two composites. In the forward construction E consists of right modules over R(1).

* [Lifting the flip](../../CatLib/TensorCategory/ExactSequence/Centrality/Flip.lean) gives the [regular basis](../../CatLib/TensorCategory/ExactSequence/Centrality/Regular.lean) for tensor automorphisms of the kernel fiber functor. This is where the characteristic and field hypotheses enter the reconstruction.
* [Translation](../../CatLib/TensorCategory/ExactSequence/Centrality/Characters.lean) acts on R(1) by central algebra automorphisms. The [Galois isomorphism](../../CatLib/TensorCategory/ExactSequence/Centrality/Galois.lean) gives a [bimodule splitting](../../CatLib/TensorCategory/ExactSequence/Centrality/Separable.lean) of multiplication. [Averaging](../../CatLib/TensorCategory/ExactSequence/Centrality/Split.lean) splits the unit.
* [Separability implies exactness of R](../../CatLib/TensorCategory/ExactSequence/Centrality/Perfect.lean). [Tensor descent](../../CatLib/TensorCategory/ExactSequence/Centrality/Descent.lean) produces the group action and the equivalences. For the reverse implication the [canonical crossing](../../CatLib/TensorCategory/ExactSequence/Centrality/Swap.lean) is equivariant and [transports](../../CatLib/TensorCategory/ExactSequence/Centrality/Transport.lean) along the comparison square. The two adjoints of any finite group equivariantization are isomorphic.

## Small index

[Theorem 6.1](../../CatLib/TensorCategory/ExactSequence/Centrality/Gap.lean) gives a cyclic action of order two without an integrality assumption. [Theorem 6.2](../../CatLib/TensorCategory/ExactSequence/Centrality/Prime.lean) gives a cyclic group of order p when the index p is prime and no smaller prime divides the integral global FP dimension. The second result uses a field in `Type` and categories in `Type 1` with small morphisms, as required by the transfer of simple dimension divisibility to characteristic zero. Both proofs use a gap in the dimensions of simple objects of the center. Every simple summand of the central algebra then maps to the unit in the relative center.

The modularization diagram of Proposition 4.2 and the examples in §6.3 are outside this reader.
