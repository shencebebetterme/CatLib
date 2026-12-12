# Definitions and theorem statements in CatLib

[Paper index](../../../papers/Influential/README.md) · [Lean checks](../../../Tests/AcademicStatements.lean) · [Higher category guide](../README.md)

The ordinary fusion and ribbon definitions agree with the conventions below. The main risk in the higher theory is **which comparison has been proved**. For example, a bijection on modifications is one part of the higher Morita theorem. It leaves open whether every bimodule functor occurs and whether the comparisons compose coherently.

This is a targeted comparison of the ordinary foundations, selected results from papers 01–80 and the principal definitions and endpoints of phases 0–10. The [inventory](../../../papers/Influential/Proofs.md) links 1,165 declarations. Lean checks each against its declared type. This review does not certify a separate match with the literature for every declaration.

## Scope of the higher results

| Topic | Result available in Lean | What remains to reach the cited formulation |
| --- | --- | --- |
| [Semisimplicity and reconstruction](Foundations.md) | A generator gives a linear comparison and a biequivalence with a module bicategory. The finite semisimple input includes decomposition into simples. | Derive decomposition from the shorter axioms. Prove completeness and finiteness in the reverse construction. |
| [Algebras and modules](Algebra.md) | Strong algebra maps in a Gray monoid. Deligne presentations in 2Vect with comparisons on algebra classes, hom categories and module bicategories. | Identify those presentations with a coherent ambient Gray realization. |
| [Higher Morita theory](Algebra.md) | For fixed pseudofunctors, evaluation on the regular module is fully faithful on the category of transformations. The ordered model has a separate biequivalence. | Establish the inverse by relative tensoring and the coherence and essential surjectivity in [Décoppet, Theorem 5.1.2](https://arxiv.org/pdf/2208.08722#page=42). |
| [Centers and condensation](Algebra.md) | Scalar center comparison and braided transport for bitorsors. Local module bicategories and a 2Vect comparison of underlying bicategories. | Prove braided Morita invariance and the braided multifusion theorem for general étale algebras. A Lagrangian test needs a braided equivalence. |
| [Pointed models](Pointed.md) and [rigidity](Foundations.md) | Fourth cohomology classifies scalar pentagonators at fixed degrees. There are separate graded convolution, centralizer and bounded-rank results. | Construct the completed twisted monoidal 2-category, compare left and right module conventions in its center, and extend classification beyond the scalar models. |
| [Higher dimensions and structure](Foundations.md) | The state-sum dimension is a sum of reciprocal loop dimensions. Reconstruction of the unit component concerns the underlying bicategory. | Distinguish the [separability invariant](../Structural/Dimension/README.md) and construct a Morita witness for the general connected reduction. |
| [Traces and state sums](Traces.md) | Normalized 10j contraction at fixed incidences. [Finite gauge models](Pointed.md) have ordered Pachner identities and a quotient invariant. | Derive the full pivotal calculus and prove general independence of skeleton, order and triangulation. |

## Ordinary fusion categories

Fix a rigid monoidal structure on a linear abelian category, with tensor bilinear on morphisms. [EGNO, Definition 4.1.1](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=82) uses finite semisimplicity and scalar endomorphisms of the unit. [ENO, §2.1](https://arxiv.org/pdf/math/0203060#page=3) uses the simple-unit formulation over an algebraically closed field. The [recognition theorems](../../TensorCategory/Semisimple/Recognition.lean) prove the following comparisons for the [library predicates](../../TensorCategory/Laws.lean).

* `IsMultifusionCategory k C` is equivalent to finite-dimensional Hom spaces, finitely many simple isomorphism classes and decomposition of every object as a finite direct sum of simples. In the reverse direction, finite length and the needed projective covers follow from semisimplicity.
* `IsFusionCategory k C` adds bijectivity of the canonical map `k → End(𝟙)`. This makes the unit split simple. Over an arbitrary field, simplicity by itself only forces a division endomorphism ring.
* Over an algebraically closed field, one can replace the scalar test by `Simple (𝟙_ C)`. The equivalence needs no characteristic-zero assumption.

## Pivotal, ribbon and modular conventions

1. A [pivot](../../TensorCategory/Pivotal/Basic.lean) is a natural isomorphism from the identity to double dual compatible with tensor. The [unit component](../../TensorCategory/Pivotal/Trace.lean) is proved. The [trace comparison](../../TensorCategory/Pivotal/SphericalTrace.lean) identifies equality of left and right traces on all endomorphisms with equality of the dimensions of each object and its dual over an algebraically closed field in the multifusion setting. Compare [EGNO, Definitions 4.7.7 and 4.7.14](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=91).
2. A [twist](../../TensorCategory/Braided/Twist.lean) is a natural automorphism satisfying balancing. Its [unit value](../../FusionCategory/Center/Trace.lean) follows. A [ribbon](../../TensorCategory/Ribbon/Basic.lean) also commutes with duality. The [hierarchy](../../TensorCategory/Ribbon/Hierarchy.lean) derives sphericality and calls a ribbon fusion category premodular.
3. `ModularTensorCategory` adds nonsingularity of the unnormalized matrix of ribbon traces of **positive double braidings**, as in [DGNO, equation (17) and Definition 2.31](https://arxiv.org/pdf/0906.0620#page=14). Over an algebraically closed field of characteristic zero the [Müger criterion](../../Modular/MugerCriterion.lean) says that the transparent objects are exactly finite sums of the unit. See [EGNO, Theorem 8.20.7](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=258).
4. With $d_a=S_{0a}$ and $D=\sum_a d_a^2$, the [Verlinde formula](../../Modular/VerlindeOver.lean) uses the **dual output label**, as in [EGNO, equation (8.54)](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=244).

$$
D\,\dim_k\operatorname{Hom}(X_m,X_i\otimes X_j)
= \sum_a \frac{S_{ai}S_{aj}S_{a,m^*}}{d_a}.
$$

The [modular datum](../../Modular/DatumOfRibbon.lean) has $T_i=\theta_i^{-1}$ following [EGNO, Proposition 8.17.2](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=249). Read the twist and the datum separately when comparing tables. The [statement tests](../../../Tests/AcademicStatements.lean) write out the transparency criterion, trace condition, fusion multiplicity and inverse twist to catch changes in these conventions.

## Corrections to the ordinary paper guides

* [54 · Near-group categories](../../../papers/Influential/Classification.md#p54) now requires **abelian** $G$ for the bound $|G|\leq m+1$ at $m>0$. The [dihedral example](https://arxiv.org/pdf/1309.4822#page=22) has order eight and $m=2$. [Theorem A.14(i)](https://arxiv.org/pdf/1309.4822#page=25) gives the abelian bound. The existing Lean proof concerns a specified complex $C_3$ table.
* [21 and 26](../../../papers/Influential/Morita.md#p21) specify the presentation of the super-Witt group and the chosen Deligne product. [37 and 38](../../../papers/Influential/Fusion.md#p37) identify the coefficient field and the level of equivalence on deformation classes.
* [39, 45 and 49](../../../papers/Influential/Foundations.md#p39) distinguish formal words in coherence, specify the quasi-tensor assumptions and state the local finiteness and field hypotheses for the trace radical.
* [59–63](../../../papers/Influential/Symmetry.md#p59) clarify cocycle normalization, splitting, tensor actions and gauging. [65](../../../papers/Influential/Topology.md#p65) requires the pentagon before extracting scalar symbols. [74 and 75](../../../papers/Influential/Reconstruction.md#p74) specify rigidity, Frobenius normalization and the exactness and scalar hypotheses for reconstruction.

## Reproduce the checks

Run from the repository root.

```sh
lake build CatLib papers
lake env lean -DautoImplicit=false Tests/AcademicStatements.lean
```

The standalone file checks the explicit formulas, the boundary counterexample and the axiom dependencies of 17 declarations. The [paper checks](../../../papers/Influential/README.md#checking-the-proofs) cover the readers separately.
