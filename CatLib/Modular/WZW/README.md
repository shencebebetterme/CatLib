# WZW in CatLib

For a simple Lie algebra of Dynkin type `g` and a nonnegative integral level `k`, `W g k` is the modular tensor category over ℂ obtained from the quantum group at a root of unity. All four classical series and all five exceptional types are covered. The construction uses the full weight lattice.

See the [Lean declarations](../../../results/WZW.lean), the [all-type client](../../../Tests/WZWAllTypes.lean) and the [explicit models](../../../Tests/WZWModels.lean).

## Choosing a category

```lean
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory
noncomputable section

example (g : DynkinType) (k : ℕ) : ModularTensorCategory ℂ (W g k) := inferInstance
example (g : DynkinType) (k : ℕ) : Weight g k ≃ SimpleClass (W g k) :=
  (quantumModel g k).labels
example (g : DynkinType) (k : ℕ) (a : Weight g k) : W g k :=
  (quantumModel g k).line a
example : ModularTensorCategory ℂ (W .E₈ 2) := inferInstance

example : ModularTensorCategory ℂ (model (.A 2) 1).C := inferInstance
example : Nat.card (SimpleClass (model (.A 2) 1).C) = 3 :=
  (model (.A 2) 1).rank.trans (by decide)

example (k : ℕ) : Model (.A 1) k := model (.A 1) k
example (k : ℕ) : Model (.A 1) k := Model.quantumRankOne k
example (k : ℕ) : Model (.A 3) k := Model.quantumA 3 k
example (k : ℕ) : Model (.B 2) k := Model.quantumB 2 k
example (k : ℕ) : Model (.C 4) k := Model.quantumC 4 k
example (k : ℕ) : Model (.D 4) k := Model.quantumD 4 k
example (k : ℕ) : Model .E₆ k := Model.quantumE6 k
example (k : ℕ) : Model .E₇ k := Model.quantumE7 k
example (k : ℕ) : Model .E₈ k := Model.quantumE8At k
example (k : ℕ) : Model .F₄ k := Model.quantumF4 k
example (k : ℕ) : Model .G₂ k := Model.quantumG2 k
example : Model (.A 2) 3 := model (.A 2) 3
example : Model (.C 3) 2 := model (.C 3) 2
```

The [quantum-group model](../../Models/WZW/AllTypes.lean) `m := quantumModel g k` supplies the category `m.C`, the bijection `m.labels` with simple classes, representatives `m.line a`, and their conformal twists `m.twist a`. The [selector](../../Models/WZW/Model.lean) `model g k` picks explicit presentations for A₁, level zero and certain level-one cases. The compatibility function `model? g k` always returns `some (model g k)`.

| Type and level | Constructor | Construction and comparison |
| --- | --- | --- |
| Every type at level zero | `Model.trivial t` or `Model.quantumLevelZero t` | One simple. The normalized matrix is `[1]`. |
| Aₙ at every level | `Model.quantumA n k` for `[NeZero n]` | Quantum-group category with normalized S-matrix, dimensions, twists and fusion ranks. |
| Bₙ at every level | `Model.quantumB n k hn` for `hn : 2 ≤ n` | Odd orthogonal series, including the spin labels. |
| Dₙ at every level | `Model.quantumD n k hn` for `hn : 4 ≤ n` | Even orthogonal series, including both half-spin labels. |
| Cₙ at every level | `Model.quantumC n k hn` for `hn : 2 ≤ n` | Symplectic category with the same comparisons. The bound can be inferred at concrete ranks. |
| A₁ at every level | `Model.rankOne k` | Racah model, with equality of the normalized Kac–Peterson matrix and the tensor multiplicities. |
| A₁ at every level | `Model.quantumRankOne k` | [Lusztig modules in the trace quotient](../../Models/WZW/A1Quantum.lean), with the same normalized matrix, dimensions, twists and multiplicities. |
| Aₙ at level one | `Model.typeA n` for `[NeZero n]` | Pointed category on `ZMod (n+1)` with the carry cocycle, Casimir twist, and explicit Fourier matrix. The general Kac–Peterson comparison in this row is open beyond A₁. |
| E₆ at every level | `Model.quantumE6 k` | [Two dual 27-dimensional generators](TypeE6Closure.lean) with normalized S-matrix, dimensions, twists and fusion ranks. |
| E₇ at every level | `Model.quantumE7 k` | [56-dimensional generator](TypeE7Closure.lean) with the same comparisons. |
| E₈ at every level | `Model.quantumE8At k` | [248-dimensional adjoint generator](TypeE8Final.lean) with the same comparisons. |
| F₄ at every level | `Model.quantumF4 k` | [26-dimensional generator](TypeFClosure.lean) with normalized S-matrix, dimensions, twists and fusion ranks. |
| G₂ at every level | `Model.quantumG2 k` | [Seven-dimensional generator](TypeGClosure.lean) with normalized S-matrix, dimensions, twists and fusion ranks. |
| E₈ at level one | `Model.e8` or `Model.quantumE8` | One simple, with the normalized matrix and tensor multiplicity checked. |
| G₂ and F₄ at level one | `Model.g2`, `Model.f4` | Fibonacci and its reverse. The matrices and tensor multiplicities match the all-type formulas. |

The following theorems apply to `quantumModel g k` uniformly.

| Theorem | Identification |
| --- | --- |
| `quantumModel_labels_vacuum` | The zero label is the tensor unit. |
| `quantumModel_labels_charge` | Charge conjugation gives categorical duality. |
| `quantumModel_qdim` | The categorical dimension is the positive Weyl sine product. |
| `quantumModel_normalizedS` | The normalized categorical S-matrix is the Kac–Peterson matrix. |
| `quantumModel_verlinde_finrank` | Each Verlinde coefficient is the dimension of the corresponding space of intertwiners. |

The categorical S-matrix is the raw Hopf trace. Multiplying it by the vacuum entry of `t.normalizedS k` gives the Kac–Peterson normalization.

The default A₁ model remains the Racah construction. The [quantum-group model](../../Models/WZW/A1QuantumModel.lean) is also available directly. An equivalence between these realizations or to integrable affine modules is a separate theorem.

## Data for every type and level

Import `CatLib.Modular.WZW`. Choose `t : DynkinType` from `.A n`, `.B n`, `.C n`, `.D n`, `.E₆`, `.E₇`, `.E₈`, `.F₄`, `.G₂` and `k : ℕ`. The classical ranks start at 1, 2, 2 and 4 respectively. Both B₂ and C₂ are available. Node order follows Mathlib. G₂ starts with its long root.

* `Weight t k` uses all nonnegative Dynkin coordinates of comark sum at most `k`. Its finite enumeration is executable. The [highest-root calculation](HighestRoot.lean) and [shifted alcove equivalence](Alcove.lean) justify this test.
* The basic form gives long roots squared length two. Put `κ = k + h∨` and let `D` be the lacing number. The deformation parameter is `exp(πi/(Dκ))`. The Gaussian and normalized S use the coroot translation lattice `κQ∨`.
* The positive Fourier convention gives `S² = C` and `(S T⁻¹)³ = γ C`, where `C` is charge conjugation and `‖γ‖ = 1`. See [Charge](Charge.lean), [ModularRelation](ModularRelation.lean), and [TwistOrder](TwistOrder.lean). The [Weyl denominator](../../LieTheory/RootSystem/Denominator.lean) fixes the vacuum normalization. The [sine product](GlobalDimension.lean) is strictly positive.
* `t.verlinde k a b c` is the coefficient of character `c` in the product of `a` and `b` in the normalized character basis. [Reduction](Reduction.lean) proves the affine signs and wall cancellation. [Verlinde](Verlinde.lean) proves the formula, associativity, duality and the folding formula. [KacWalton](KacWalton.lean) derives the classical character decomposition from the formal Weyl numerator. [AffineRacah](AffineRacah.lean) proves finite support and the affine sum, which computes actual [intertwiner dimensions](../../Models/WZW/KacWalton.lean). [DynkinType.verlinde_nat](AllTypes.lean) proves nonnegative integrality for every type and level. The all-type Fourier matrices and complex coefficients are noncomputable definitions in Lean.

For example, at A₂ level three the coefficient of the adjoint in its square is two. The proof uses its three character values and orthogonality. The [all-type test](../../../Tests/WZWAllTypes.lean) also verifies that the corresponding Hom space in `W (.A 2) 3` has dimension two.

```lean
example : (DynkinType.A 2).verlinde 3 A2Adjoint.adjoint A2Adjoint.adjoint
    A2Adjoint.adjoint = 2 := A2Adjoint.multiplicity
```

## Quantum-group construction

The [divided-power specialization](DividedPowers.lean) `t.restricted k` is a Hopf algebra with bijective antipode. The construction uses the following categories of modules.

* `t.Representations k` contains all finite-dimensional representations of the specialized algebra.
* `t.GradedRep k` is the full subcategory of modules admitting a homogeneous basis. Its morphisms are all intertwiners.
* `t.WeightModules k` retains an integral grading and requires morphisms to preserve it. This distinction matters because different weights can have identical torus eigenvalues. [WeightProjector](../../HopfAlgebra/Quantum/WeightProjector.lean) recovers homogeneous bases from weight spaces. The graded category is [abelian](../../HopfAlgebra/Quantum/WeightAbelian.lean), [rigid](../../HopfAlgebra/Quantum/WeightRigid.lean) and [pivotal](WeightPivotal.lean), with an exact fiber functor. The pivot is [spherical](Spherical.lean) for all types and levels. The two traces agree even on intertwiners that ignore the integral grading. Large divided powers vanish by finite support. These definitions do not require the toral binomials to have the prescribed eigenvalues on every weight of an arbitrary module.

* `t.TypeOneModules k` is the [full tensor subcategory](TypeOne.lean) where the toral binomials have the prescribed integral eigenvalues. The [coproduct](../../HopfAlgebra/Quantum/ToralCoproduct.lean) and [antipode](../../HopfAlgebra/Quantum/IntegralDual.lean) formulas give tensor and dual closure. It is abelian, rigid and spherical. The exact functor to ordinary finite representations is [fully faithful](../../HopfAlgebra/Quantum/TypeOne.lean). Each simple reflection has an invertible [quantum Weyl operator](../../HopfAlgebra/Quantum/WeylOperator.lean).

### Highest weights

[HighestQuotient](HighestQuotient.lean) forms the cyclic module with the torus, raising and lowering relations of the label. [HighestStraightening](HighestStraightening.lean) gives its toral binomial eigenvalues, generation by the negative half and the exact lengths of the simple-root strings on any nonzero highest vector. [HighestLine](HighestLine.lean) proves that the highest weight space in a simple graded target is a line. [SimpleHighest](SimpleHighest.lean) proves existence and uniqueness of the isomorphism between two such targets that matches the chosen highest vectors.

`a.alcoveModule` in [AlcoveModule](AlcoveModule.lean) selects a finite-dimensional simple graded target for **every label in every type**. Its distinguished vector is `a.alcoveVector`. The canonical map `a.alcoveProjection` from the universal module is surjective. The [toral binomials](../../HopfAlgebra/Quantum/IntegralWeight.lean) have the prescribed eigenvalues throughout the simple target. The following constructions apply at all levels.

| Type | Proof for a label `a` | Source of the fundamental weights |
| --- | --- | --- |
| A | `a.realizable_A` | [Minuscule modules](Minuscule.lean) |
| B | `a.realizable_B` | [Spin and its tensor square](Spin.lean) |
| C, D | `a.realizable_C`, `a.realizable_D` | [Quantum exterior tensors](VectorWedge.lean) and minuscule modules |
| E₆, E₇ | `a.realizable_E₆`, `a.realizable_E₇` | [Exterior tensors, adjoint modules and contraction](ExceptionalRealizable.lean) |
| E₈ | `a.realizable_E₈` | [Adjoint](E8Adjoint.lean), [exterior tensors](E8Wedge.lean) and [contraction](E8Contraction.lean) |
| F₄ | `a.realizable_F₄` | [The 26-dimensional module](F4Short.lean) and [matched pairs](F4Realizable.lean) |
| G₂ | `a.realizable_G₂` | [The seven-dimensional module and its square](G2Realizable.lean) |

Use `a.integrableModule` in the type-one category. The underlying [ungraded representation](AlcoveRepresentation.lean) is also simple, since the specialized algebra realizes its individual weight projectors. The [standalone client](../../../Tests/WZWAlcoveModule.lean) uses the following embedding of all alcove labels. The ambient category can have additional simple objects.

```lean
import CatLib.Modular.WZW

open CatLib CatLib.WZW CategoryTheory
noncomputable section

example (t : DynkinType) (k : ℕ) : Weight t k ↪ SimpleClass (t.WeightModules k) :=
  Weight.alcoveClasses t k

example (k : ℕ) (a : Weight .E₈ k) : Simple a.alcoveModule := inferInstance

example {t : DynkinType} {k : ℕ} (a : Weight t k) : a.alcoveModule.HasIntegralWeights :=
  a.alcoveModule_integral
```

For A₁ the [universal module](HighestRankOne.lean) itself is finite and simple. Its [canonical projection is an isomorphism](HighestRankOneTrace.lean), and its pivotal dimension is the WZW quantum dimension. For general rank, finite dimensionality and the Weyl character formula for the universal module remain open.

### Characters and tensor products

[MinusculeCriterion](MinusculeCriterion.lean) decides the minuscule condition by the highest root of the dual system. [MinusculeCharacter](MinusculeCharacter.lean) proves the Weyl character formula and the pivotal dimension of the orbit module. For any minuscule `a`, [MinusculeFusion](MinusculeFusion.lean) proves that `t.verlinde k a b c` equals one if `c.shifted - b.shifted` belongs to the Weyl orbit of `a.vector`, and zero otherwise.

When both inputs are minuscule, [MinusculeTensor](MinusculeTensor.lean) identifies coefficient one with occurrence of the simple highest module as a subquotient of the actual tensor product. This result concerns occurrence before the trace quotient. The [A₂ test](../../../Tests/WZWMinusculeFusion.lean) exhibits the adjoint as a subquotient of the two fundamental modules at level three.

[CharacterTriangular](CharacterTriangular.lean) expands the actual weight sums in the Weyl basis with a unitriangular change of basis. Consequently [CharacterSeparation](CharacterSeparation.lean) proves that the actual character matrix is invertible, without assuming the Weyl character formula for the chosen simples. The [central loop](LongestLoop.lean) with a suitable probe splits extensions of different simples. A lift of the highest line [splits each self-extension](AlcoveSelfExtension.lean).

[AlcoveSemisimple](AlcoveSemisimple.lean) gives an unconditional decomposition of every type-one module whose weights have level at most `k`. In particular, `a.tensor_decomposition b h` exhibits a direct sum of alcove simples whenever `h : t.level a.val + t.level b.val ≤ k`. This splitting takes place before quotienting. See the [standalone test](../../../Tests/WZWAlcoveSemisimple.lean).

### From character probes to a modular category

[ClosedSemisimple](ClosedSemisimple.lean) extends complete reducibility to level bound `k+1` at the same root of unity. [VacuumExtensions](VacuumExtensions.lean) proves that every interior simple has nonzero pivotal dimension. As a result, [AlcoveModular](AlcoveModular.lean) requires only tensor closure in the trace quotient.

A probe is an actual character evaluated at a shifted weight, including on the first affine wall. [ProbeComparison](ProbeComparison.lean) and [ProbeIsolation](ProbeIsolation.lean) compare the traces of a tensor product with the numerical Verlinde coefficients. They only require character formulas for the second factor and the probes. The [multiplicity bound](MinusculeMultiplicity.lean) and [dimension ratio](ProbeMultiplicity.lean) then propagate the dimension formula along vector steps.

* In type A, the [exterior probes](TypeAProbe.lean) give a generating polynomial whose linear factors isolate the individual vector shifts. [TypeAClosure](TypeAClosure.lean) proves that each allowed interior shift occurs and every wall summand has dimension zero.
* In type B, [spin interpolation](TypeBExterior.lean) determines the fundamental characters even at level two. The [zero weight](TypeBFusion.lean) contributes a diagonal term exactly when the spin coefficient is positive. [TypeBClosure](TypeBClosure.lean) combines the vector rule with the first-wall calculation at level one.
* In type D, both [half-spin labels](TypeDExterior.lean) enter the proof. Rigidity along the vector strings leaves two possible endpoint shifts. The [fundamental characters](TypeDString.lean) separate them. [TypeDClosure](TypeDClosure.lean) gives the resulting category.
* In type C, [reciprocity](CharacterReciprocity.lean) and [interpolation](TypeCExterior.lean) first determine the fundamental characters. A reciprocal pair of vector letters detects the two possible directions of a step. [Rigidity](TypeCString.lean) determines the reverse step from the preceding forward step. [TypeCClosure](TypeCClosure.lean) gives the symplectic modular category.
* In E₆ the [two minuscule representations](TypeE6Fusion.lean) give directed tensor steps. [Reversing a step](TypeE6Edge.lean) uses the other representation. [TypeE6Solve](TypeE6Solve.lean) resolves the rows in order of level and a secondary grading.
* In E₇ several simple summands can share a twist. The [minuscule character](TypeE7Collision.lean) distinguishes these pairs. [TypeE7Special](TypeE7Special.lean) uses neighboring products and four independent tests for the remaining two families. See the [exceptional models client](../../../Tests/WZWExceptional.lean).
* In E₈ the adjoint reaches level `k+2`. The [indecomposable trace](IndecomposableTrace.lean) allows the [outer summand](TypeE8Row.lean) to be counted at its affine reflection. [Highest-weight translation](HighestTranslation.lean) and the [diagonal bound](TypeE8Diagonal.lean) control multiplicities. [Two five-candidate rows](TypeE8Residual.lean) require [polynomial identities at primitive roots](TypeE8FiveTests.lean). [TypeE8Solve](TypeE8Solve.lean) finishes the induction. [TypeE8Final](TypeE8Final.lean) also handles levels zero and one, where only the vacuum is present.
* For F₄, the [vector rule](TypeFFusion.lean) includes two possible diagonal contributions. A [bound on their multiplicity](TypeFDiagonal.lean) controls the signs of the trace comparison. An [arc on the unit circle](PhaseTests.lean) separates the remaining shifts. [TypeFSolve](TypeFSolve.lean) proves tensor closure by induction on level and height. See the [client](../../../Tests/WZWTypeF.lean).
* For G₂, [balancing on the first wall](ClosedBalancing.lean) supplies the twist and its inverse as additional tests. The [vector character](TypeGTest.lean) separates the highest short root. The [remaining three summands](TypeGResidual.lean) are distinguished by their twists. [TypeGClosure](TypeGClosure.lean) constructs the category at every level. The [client](../../../Tests/WZWTypeG.lean) checks both comparison theorems.

[AlcoveOrthogonality](AlcoveOrthogonality.lean) compares the resulting categorical S-matrix with the Weyl character basis. Once the dimensions agree, orthogonality eliminates each lower coefficient of the triangular expansion. [AlcoveVerlinde](AlcoveVerlinde.lean) identifies the normalized S-matrix, the duality permutation and every tensor multiplicity. The [standalone client](../../../Tests/WZWClassicalCharacters.lean) checks the character and dimension theorems.

### The quotient of the generated category

[Alcove tensors](TiltingClosure.lean) form the rigid additive category generated by the alcove modules and their direct summands before taking the trace quotient. An [indecomposable survives](TiltingDimension.lean) exactly when every weight satisfies the level bound. [Specializing the integral character](TiltingSpecialization.lean) preserves this test at roots with the same squared order. The construction of indecomposables in the generated category uses fundamental weights available at level `k`. The full type-one category contains a [universal indecomposable Weyl module](WeylExistence.lean) for every dominant weight. Inside the alcove this recovers the integrable module. Every object has a [direct summand with both Weyl filtrations](../../Models/WZW/WeylLift.lean) whose inclusion becomes an isomorphism in the quotient. Identifying the generated category with the full subcategory defined by Weyl and dual Weyl filtrations remains open.

The [comparison](../../Models/WZW/TiltingQuotient.lean) with `W t k` is a linear braided equivalence preserving the twist. The [fusion formulas](../../Models/WZW/AlcoveFusion.lean) and the [positive trace pairings](../../Models/WZW/TracePairing.lean) hold on the quotient itself. The binary tensor presentation gives unitary braidings, twists and unit constraints. The [Gram determinant](../../FusionCategory/Unitarity/AssociatorGram.lean) of the associator is one on each channel when the two outer objects are isomorphic. This gives isometries on multiplicity-one channels. Full associator unitarity remains open.

### Braiding and the quotient

The [Cartan factor](CartanFactor.lean) is natural for grading-preserving intertwiners. Its scalar is a bicharacter whose square is the level pairing. For each simple root, [RootFactor](RootFactor.lean) truncates the unipotent series at the first vanishing quantum factorial. The [coefficientwise identity](../../HopfAlgebra/Quantum/RootFactorIntegral.lean) is specialized before summation. The resulting [root crossing](RootCrossing.lean) intertwines all divided powers at that node, including orders where the quantum factorial vanishes. The two [coproduct identities](../../HopfAlgebra/Quantum/RootFactorCoproduct.lean) give [both hexagons](RootBraiding.lean) on the underlying vector spaces. In rank one `DynkinType.braidingA1 k` gives a braiding on all graded modules. The [quantum Weyl operators](../../HopfAlgebra/Quantum/WeylOffDiagonal.lean) conjugate every divided-power generator. The [tensor identity](../../HopfAlgebra/Quantum/WeylCoboundary.lean) identifies each simple-root factor with a coboundary. The identity [telescopes](../../HopfAlgebra/Quantum/WeylProduct.lean) for ordered products along arbitrary words. The [longest-word crossing](LongestCrossing.lean) is a natural isomorphism of type-one modules once the word acts by opposition on all simple generators. [Reversal of triples](LongestCactus.lean) and the [highest-vector hexagon](HighestHexagon.lean) put every alcove module in a [braided tensor subcategory](LongestHexagon.lean). The proofs for [single](LongestAction.lean), [double](DoubleEdgeAction.lean) and [triple](TripleEdgeAction.lean) bonds provide `t.longestAction k` in all finite types. The [reflected commutator](../../HopfAlgebra/Quantum/TripleEdgeComm.lean) is uniform in the root-string length. The generic identities are specialized only after clearing the quantum factorials.

For `h := t.longestAction k`, every `h.line a` has the [conformal twist](LongestTwist.lean). [Projection to the highest line](MonodromyTop.lean) and [pivotal contraction](PivotalPartial.lean) compute the [Hopf link](LongestTrace.lean). Its scalar is the dimension of the first module times the actual character of the second evaluated at the shifted first weight. When both have Weyl characters, this is the Kac–Peterson entry divided by the vacuum entry. [Ribbon restriction](LongestRibbon.lean) and [the trace quotient](LongestProjection.lean) preserve these traces. With the two inputs above, [LongestSupported](LongestSupported.lean) constructs the ribbon fusion category, and [LongestModular](LongestModular.lean) proves modularity, the normalized S-matrix, dual labels and Verlinde multiplicities.

[HighestTwist](HighestTwist.lean) computes the Drinfeld isomorphism on highest vectors when the braiding there agrees with the Cartan swap. This recovers the conformal twist on each simple highest module. For A₁ the normalization holds unconditionally. In the [ribbon ambient category](RibbonAmbient.lean), `a.alcoveRibbonA1` has the WZW [twist](RibbonTwist.lean) and quantum dimension for every level. Its [image](RibbonProjection.lean) in the semisimple trace quotient retains [both scalars](ProjectedTwist.lean). These objects give an injection into the simple classes of that quotient. The full ambient quotient need not have finite rank.

For A₁ the [fundamental tensor rule](A1FusionStep.lean) follows by splitting two distinct highest-weight summands. At the level wall the [string of weight `k+1`](A1Strings.lean) is simple of pivotal dimension zero and disappears under [projection](ProjectedSplitting.lean). The [path recurrence](../../FusionCategory/PathRule.lean) proves closure of the alcove support and computes every multiplicity. The [resulting ribbon fusion category](../../Models/WZW/A1Supported.lean) has exactly `k+1` simple classes. An independent [Verlinde computation](../../Models/WZW/A1Verlinde.lean) and [balancing](Premodular.lean) identify its S-matrix and prove modularity. See the [client](../../../Tests/WZWA1Quantum.lean).

[Model.ofSurvivingClosed](../../Models/WZW/Alcove.lean) constructs a labelled modular category from closure alone. The [uniform theorem](AllTypes.lean) proves this hypothesis and the dimension formula in every finite simple type.

### Comparing another ribbon category with WZW data

[Fusion](Fusion.lean) identifies the quantum dimensions, dual labels and tensor multiplicities of a ribbon fusion category from its normalized Hopf-link matrix and vacuum label. Conversely, [Premodular](Premodular.lean) proves modularity from the twists, dimensions and tensor multiplicities. For computations before taking the quotient, [FromBalancing](FromBalancing.lean) derives the Hopf-link formula from a tensor decomposition with a negligible complement.

The affine geometry uses the [vendored TauCeti modules](../../../vendor/TauCeti/README.md). The main mathematical references are Bakalov–Kirillov §3.3, Lusztig's *Introduction to Quantum Groups*, and Andersen–Paradowski's *Fusion categories arising from semisimple Lie algebras*.
