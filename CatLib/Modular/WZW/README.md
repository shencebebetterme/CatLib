# WZW in CatLib

For a quick reference, see the [Lean declarations](../../../results/WZW.lean) and the [standalone model client](../../../Tests/WZWModels.lean).

## Choosing a category

```lean
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory
noncomputable section

example : ModularTensorCategory ℂ (model (.A 2) 1).C := inferInstance
example : Nat.card (SimpleClass (model (.A 2) 1).C) = 3 :=
  (model (.A 2) 1).rank.trans (by decide)

example (k : ℕ) : Model (.A 1) k := model (.A 1) k
```

A [model](../../Models/WZW/Model.lean) supplies a modular category `m.C`, the bijection `m.labels` with its simple classes, representative lines `m.line a`, and the conformal twist on each line. Use `model? t k` to inspect availability. For variable ranks or levels the direct constructors avoid case analysis.

| Type and level | Constructor | Construction and comparison |
| --- | --- | --- |
| Every type at level zero | `Model.trivial t` | One simple. The normalized matrix is `[1]`. |
| A₁ at every level | `Model.rankOne k` | Racah model, with equality of the normalized Kac–Peterson matrix and the tensor multiplicities. |
| Aₙ at level one | `Model.typeA n` for `[NeZero n]` | Pointed category on `ZMod (n+1)` with the carry cocycle, Casimir twist, and explicit Fourier matrix. The general Kac–Peterson comparison in this row is open beyond A₁. |
| E₈ at level one | `Model.e8` | One simple, with the normalized matrix and tensor multiplicity checked. |
| G₂ and F₄ at level one | `Model.g2`, `Model.f4` | Fibonacci and its reverse. The matrices and tensor multiplicities match the all-type formulas. |

These models are constructed independently. An equivalence to the semisimplification of the specialized quantum group or to integrable affine modules is a separate theorem.

## Data for every type and level

Import `CatLib.Modular.WZW`. Choose `t : DynkinType` from `.A n`, `.B n`, `.C n`, `.D n`, `.E₆`, `.E₇`, `.E₈`, `.F₄`, `.G₂` and `k : ℕ`. The classical ranks start at 1, 2, 2 and 4 respectively. Both B₂ and C₂ are available. Node order follows Mathlib. G₂ starts with its long root.

* `Weight t k` uses all nonnegative Dynkin coordinates of comark sum at most `k`. Its finite enumeration is executable. The [highest-root calculation](HighestRoot.lean) and [shifted alcove equivalence](Alcove.lean) justify this test.
* The basic form gives long roots squared length two. Put `κ = k + h∨` and let `D` be the lacing number. The deformation parameter is `exp(πi/(Dκ))`. The Gaussian and normalized S use the coroot translation lattice `κQ∨`.
* The positive Fourier convention gives `S² = C` and `(S T⁻¹)³ = γ C`, where `C` is charge conjugation and `‖γ‖ = 1`. See [Charge](Charge.lean), [ModularRelation](ModularRelation.lean), and [TwistOrder](TwistOrder.lean). The [Weyl denominator](../../LieTheory/RootSystem/Denominator.lean) fixes the vacuum normalization. The [sine product](GlobalDimension.lean) is strictly positive.
* `t.verlinde k a b c` is the coefficient of character `c` in the product of `a` and `b` in the normalized character basis. [Reduction](Reduction.lean) proves the affine signs and wall cancellation. [Verlinde](Verlinde.lean) proves the formula, associativity, duality and the Kac–Walton sum given a classical character decomposition. General nonnegative integrality still requires further proof. The all-type Fourier matrices and complex coefficients are noncomputable definitions in Lean.

For example, at A₂ level three the coefficient of the adjoint in its square is two. The proof uses its three character values and orthogonality. There is no concrete category for this pair in the selector yet.

```lean
example : (DynkinType.A 2).verlinde 3 A2Adjoint.adjoint A2Adjoint.adjoint
    A2Adjoint.adjoint = 2 := A2Adjoint.multiplicity
```

## Quantum-group construction

1. [Divided powers](DividedPowers.lean) specialize the Laurent integral form by base change. The resulting Hopf algebra `t.restricted k` has bijective antipode. The bialgebra comparison forgets the extra divided-power generators on representations.
2. [Representations](Representations.lean) gives the ambient rigid tensor category of finite-dimensional modules and a monoidal subcategory of objects admitting integral weight bases. A grading distinguishes weights even when the toral eigenvalues coincide. Finite support forces sufficiently high divided powers to vanish.
3. [HighestQuotient](HighestQuotient.lean) constructs a cyclic module with the prescribed highest-vector relations. The vacuum gives the trivial representation. Nonvanishing, finite dimensionality and the Weyl character theorem for all labels remain open. [WeightCharacter](WeightCharacter.lean) proves that the cleared formal character identity implies the correct pivotal dimension, using the [trace of the quantum pivot](PivotTrace.lean).
4. [Tilting](Tilting.lean) proves `modularOfAlcove`. It takes a ribbon ambient category, an additive tensor and dual closed tilting family with classified indecomposables and their dimension signs, integrable labels, and a scaled Hopf-link formula. It constructs the trace quotient and proves modularity. [FromBalancing](FromBalancing.lean) replaces the Hopf-link input by twists, dimensions and tensor splittings up to negligible summands. `Model.ofTilting` packages the resulting category in the same interface as the concrete models. [Fusion](Fusion.lean) identifies the coefficients with actual Hom-space ranks under the corresponding hypotheses.

The [Cartan factor](CartanFactor.lean) is a linear automorphism on tensor spaces with chosen homogeneous bases. Its scalar is a bicharacter whose square is the level pairing. Shifting a weight by a simple root multiplies the scalar by the expected toral eigenvalue. The root-vector part of the R-matrix is still missing.

The remaining step for a uniform category is to supply these inputs for the quantum modules. In particular the integral weight category needs a compatible braiding and ribbon structure, and the tilting family needs a classification, closure and character calculations. Neither quotient theorem assumes an already modular ambient category.

The affine geometry uses the [vendored TauCeti modules](../../../vendor/TauCeti/README.md). The main mathematical references are Bakalov–Kirillov §3.3, Lusztig's *Introduction to Quantum Groups*, and Andersen–Paradowski's *Fusion categories arising from semisimple Lie algebras*.
