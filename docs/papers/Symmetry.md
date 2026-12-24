# 58–64 · Finite symmetry, twisted doubles and gauging

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialSymmetry.lean)

Here `C₁` denotes the neutral component and `Cᴳ` denotes equivariant objects.
Right modules are used for the twisted double and for algebras in graded spaces.

These papers connect two ways a finite group enters a fusion category. Grading by `G` gives explicit subgroup models and projective characters. An action of `G` gives equivariant objects, whose multiplicity spaces carry stabilizer representations. A crossed braiding relates the two constructions and explains when gauging gives a modular category.

Write `Cᴳ` for the equivariantization, `C₁` for the neutral component of a grading and `FPdim(C)` for global Frobenius–Perron dimension. A faithful grading has a nonzero component in every degree. The twisted double uses **right** representations, with `r_y r_x = θₐ(x,y) r_{xy}` on the flux at `a`. The dates below refer to the linked preprint versions.

## Dependencies

```mermaid
flowchart TD
  A["Internal Hom and a transitive action on simples"] --> S["58 · Subgroup algebras and bimodules"]
  D["Twisted graded spaces and their center"] --> R["59 · Projective induction and additive decomposition"]
  R --> M["60 · Hopf links, twists and fusion coefficients"]
  E["Orbit induction and restriction"] --> I["61 · Stabilizer representations and equivariant Hom spaces"]
  F["Function algebra of Rep(G) and Galois descent"] --> T["62 · Crossed braiding on modules"]
  T --> O["63 · Orbifold braiding and modularity test"]
  E --> O
  E --> H["64 · The two factors of group order"]
  N["Neutral dimension and algebraic integrality"] --> H
```

## Subgroup models and the twisted double

<a id="p58"></a>
### 58 · Viktor Ostrik, [Module categories over the Drinfeld double of a finite group](https://arxiv.org/abs/math/0202130v2) (2006)

[Lean reader](../../papers/P2006_Ostrik_DrinfeldDoubleModules/Main.lean)

**Example 2.1 and the construction in §3.** For a finite group and an algebraically closed field, choose a simple `i` in a semisimple indecomposable linear module category over `Vec_G^ω`. Its stabilizer `H` supports the internal endomorphism algebra. [`exists_twistedSubgroupModuleEquivalence`](../../CatLib/FusionCategory/Pointed/StabilizerMultiplier.lean) produces a cochain and a module equivalence with right modules for `k_ψ[H]`. CatLib's associator convention gives `dψ = (ω|H)⁻¹`. The converse [semisimplicity and indecomposability](../../CatLib/FusionCategory/Pointed/SubgroupModules.lean) and the [coset parametrization of simples](../../CatLib/FusionCategory/Pointed/ModuleCosets.lean) make this model useful for calculations.

In characteristic zero [`exists_bimodulePresentation`](../../CatLib/FusionCategory/Pointed/GroupTheoreticalPresentation.lean) realizes any group-theoretical fusion category as the corresponding bimodule category. The [extended reader](../../papers/P2006_Ostrik_DrinfeldDoubleModules/README.md) proves the twisted conjugacy criterion and Theorem 3.2, classifying indecomposable modules over the double by subgroup data on `G × G`.

<a id="p59"></a>
### 59 · Simon Willerton, [The twisted Drinfeld double of a finite group via gerbes and finite groupoids](https://arxiv.org/abs/math/0503266v1) (2005)

[Lean reader](../../papers/P2005_Willerton_TwistedDrinfeldDouble/Main.lean)

**§3.3, Theorem 19, in irreducible bases.** Each conjugacy class contributes the group of virtual projective representations of a centralizer. [`simpleClassification`](../../CatLib/Models/GradedVec/Twist/DoubleSimpleClasses.lean) gives a bijection between pairs `([g],π)` and simple right modules of the normalized twisted double over any field. The induced module has [FP dimension `|[g]| dim π`](../../CatLib/Models/GradedVec/Twist/DoubleFusion.lean) over an algebraically closed field of characteristic zero.

Over an algebraically closed field of characteristic zero, the new [`representationGroup` and `representationGroup_simple`](../../CatLib/Models/GradedVec/Twist/DoubleRepresentationGroup.lean) split the actual Grothendieck group over conjugacy classes and compute the image of each simple. Each summand is written as the free abelian group on projective irreducibles with multiplier `θ_g`. This is an additive decomposition. Tensor products can mix different summands. The geometric loop transgression in Theorem 17 is outside this proof.

<a id="p60"></a>
### 60 · Antoine Coste, Terry Gannon and Philippe Ruelle, [Finite Group Modular Data](https://arxiv.org/abs/hep-th/0001158v2) (2000)

[Lean reader](../../papers/P2000_Coste_Gannon_Ruelle_FiniteGroupModularData/Main.lean)

**Equations (5.23)–(5.24), categorical form.** For a normalized 3-cocycle over ℂ, let `χᵢ(a,b)` be the trace of transport by `b` on flux `a`, extended by zero on noncommuting pairs. The [Hopf link sum](../../CatLib/Models/GradedVec/Twist/DoubleSMatrix.lean) and [`normalizedS_label`](../../CatLib/Models/GradedVec/Twist/DoubleCharacters.lean) give `Sᵢⱼ = ∑ₐ,ᵦ χᵢ(a,b)χⱼ(b,a) / |G|`. CatLib uses the positive Hopf link. The paper conjugates the trace in (5.23). [`twistScalar_label`](../../CatLib/Models/GradedVec/Twist/DoubleTMatrix.lean) gives `θᵢ = tr π(g) / dim π`, with vacuum twist one.

These formulas let one recover actual tensor multiplicities from character data through [`fusionMultiplicity_label`](../../CatLib/Models/GradedVec/Twist/DoubleVerlinde.lean). The paper's choice of a common phase for the translation matrix and its comparisons with affine modular data are outside this calculation.

## Equivariantization, descent and gauging

<a id="p61"></a>
### 61 · Sebastian Burciu and Sonia Natale, [Fusion rules of equivariantizations of fusion categories](https://arxiv.org/abs/1206.6625v2) (2019)

[Lean reader](../../papers/P2019_Burciu_Natale_FusionRulesOfEquivariantizations/Main.lean)

**Proposition 2.1, Corollary 2.2 and part of Corollary 2.13.** Let `Y` be simple in `Cᴳ` and `X` a simple constituent after forgetting. The [constituents form a single orbit](../../CatLib/TensorCategory/Equivariantization/SimpleCarrier.lean), each with multiplicity `m = dim Hom(X,U(Y))` over an algebraically closed field. For a tensor action of a finite group on a tensor category with finitely many simple classes, the [dimension formula](../../CatLib/TensorCategory/Equivariantization/OrbitDimension.lean) is `FPdim(Y) = m [G:G_X] FPdim(X)`. Over an arbitrary field the formula with `m = dim Hom(X,U(Y))` has the additional factor `dim End(X)` on the left.

The new [`multiplicityRepresentation_irreducible`](../../CatLib/TensorCategory/Equivariantization/StabilizerIrreducible.lean) proves irreducibility for the group of stabilizer lifts. Any nonzero arrow generates the space because its induced epimorphism splits after forgetting equivariance. This works for finite groups acting linearly on locally finite abelian categories in arbitrary characteristic. In the split setting the [central extension](../../CatLib/TensorCategory/Equivariantization/StabilizerCentral.lean) acts with [scalar weight one](../../CatLib/TensorCategory/Equivariantization/StabilizerExtension.lean), encoding the projective stabilizer action.

**Lemma 2.4 and Proposition 2.16.** For any equivariant object `Z`, [postcomposition](../../CatLib/TensorCategory/Equivariantization/StabilizerReciprocity.lean) gives a linear equivalence from `Hom(Y,Z)` to the stabilizer intertwiners from `Hom(X,U(Y))` to `Hom(X,U(Z))`. To lift an intertwiner, choose a nonzero generator `f : X ⟶ U(Y)`. Every nonzero coordinate of a map from `X` into the orbit sum is a stabilizer lift. The intertwiner therefore preserves the relations among the translates of `f`. The splitting after forgetting suffices for descent in any characteristic.

Over an algebraically closed field, [choosing lifts](../../CatLib/RepresentationTheory/Projective/Section.lean) gives the projective action of (2.8). Changing lifts changes the multiplier by a coboundary. The [projective Hom equivalence](../../CatLib/TensorCategory/Equivariantization/StabilizerProjective.lean) gives the dimension equality and the criterion for a monomorphism on both sides. This bundled version uses the same universe for the field and morphisms. The [client](../../Tests/StabilizerReciprocity.lean) applies it to a tensor product as in (3.2).

**Lemma 3.3 and Corollary 3.4.** For simple equivariant objects `B,D` choose constituents `Y,Z` after forgetting. The [double-coset decomposition](../../CatLib/TensorCategory/Equivariantization/OrbitSummands.lean) is an isomorphism in the equivariant category. Its projection to a double coset fixes precisely the channels indexed by pairs `(t G_Y, s G_Z)` with that [relative double coset](../../CatLib/GroupTheory/CosetPairs.lean) of `t⁻¹ * s`. It kills all other channels. The proof only needs a locally finite abelian category with a biadditive tensor product and a finite group acting by monoidal autoequivalences.

**Proposition 3.6 and Theorem 3.9.** Over an algebraically closed field with a linear tensor action, take a third simple equivariant object `A` with constituent `U`. For labels `V = T t Y` and `W = T s Z`, restrict to `T = G_U ⊓ G_V ⊓ G_W`. The [operator in (3.5)](../../CatLib/TensorCategory/Equivariantization/FusionOperator.lean) on `U ⟶ V ⊗ W` has multiplier `αU * αV⁻¹ * αW⁻¹`. Tensoring it with the multiplicity representations on `V ⟶ B.obj` and `W ⟶ D.obj` gives the same multiplier as the one on `U ⟶ A.obj`. [Evaluation](../../CatLib/TensorCategory/Equivariantization/TensorChannel.lean) intertwines these operators.

[Restriction to one pair per orbit](../../CatLib/RepresentationTheory/Projective/OrbitReciprocity.lean) gives a [linear equivalence](../../CatLib/TensorCategory/Equivariantization/FusionRule.lean) between `A ⟶ B ⊗ D` and the product of the resulting projective intertwiner spaces. Taking dimensions gives both the single orbit sum and [equation (3.6) grouped by double coset](../../CatLib/TensorCategory/Equivariantization/FusionDoubleCoset.lean), with zero three-point spaces omitted. Corollary 3.11 tests occurrence using any pair. The [client](../../Tests/EquivariantFusion.lean) starts with three simple objects, recovers an arrow from local intertwiners and applies the double-coset formula. The arguments use the chosen objects directly and require no classification of simples.

<a id="p62"></a>
### 62 · Michael Müger, [Galois extensions of braided tensor categories and braided crossed G-categories](https://arxiv.org/abs/math/0209093v2) (2004)

[Lean reader](../../papers/P2004_Muger_GaloisExtensions/Main.lean)

**Theorem 3.20, fusion case.** A fully faithful braided linear tensor functor `F : Rep(G) ⥤ C` gives the function algebra `A = F(kᴳ)` in the braided fusion category. Right modules over `A` acquire a crossed braiding, even if the image of `F` is not transparent. The [unique twisted-local degree](../../CatLib/TensorCategory/Crossed/TwistedLocalCharges.lean) of a simple is detected by monodromy with the algebra.

[`exists_crossed_recovery`](../../CatLib/TensorCategory/Crossed/TannakianRecovery.lean) specifies both the homogeneous components and the crossings on tensor quotients over an algebraically closed field. It proves that [free-module descent](../../CatLib/TensorCategory/Deequivariantization/Representation.lean) recovers the original braiding upon equivariantization. This is a way to remove and restore a Tannakian symmetry. The general spectrum computation in Theorem 3.26 is separate.

<a id="p63"></a>
### 63 · Alexander Kirillov Jr., [On G-equivariant modular categories](https://arxiv.org/abs/math/0401119v1) (2004)

[Lean reader](../../papers/P2004_Kirillov_EquivariantModularCategories/Main.lean)

**Theorems 3.9 and 3.11, braided fusion construction and adjunctions.** Given a crossed braiding, the [orbifold crossing](../../CatLib/TensorCategory/Crossed/Gauging.lean) on a homogeneous summand first sends `X_g ⊗ Y` to `gY ⊗ X_g` and then uses the equivariant structure of `Y`. This makes [the equivariantization braided fusion](../../CatLib/TensorCategory/Crossed/Centralizer.lean) over an algebraically closed field with invertible group order. Orbit induction is [both left and right adjoint](../../CatLib/TensorCategory/Equivariantization/Adjunction.lean) to restriction.

Over an algebraically closed field of characteristic zero, given ribbon structures on the gauged and neutral categories, [`gauging_modular_iff`](../../CatLib/TensorCategory/Crossed/ModularGauging.lean) tests ordinary modularity of `Cᴳ` by faithfulness of the grading and ordinary modularity of `C₁`. This uses the [Müger-center criterion for gauging](../../CatLib/TensorCategory/Crossed/Nondegenerate.lean). The paper's crossed twist and the extended Verlinde operator in §§9–10 require additional structure.

<a id="p64"></a>
### 64 · Shawn X. Cui, César Galindo, Julia Yael Plavnik and Zhenghan Wang, [On Gauging Symmetry of Modular Categories](https://arxiv.org/abs/1510.03475v3) (2016)

[Lean reader](../../papers/P2016_CuiEtAl_GaugingSymmetry/Main.lean)

**Theorem 2(2)–(3), FP dimensions.** For a faithful extension with a tensor action, `FPdim(Cᴳ) = |G|² FPdim(C₁)`. The first factor of `|G|` comes from the [grading](../../CatLib/TensorCategory/Crossed/Faithful.lean) and the second from [equivariantization](../../CatLib/TensorCategory/Equivariantization/Dimension.lean). The new [`faithful_iff_equivariant_globalFPDim` and `equivariant_weaklyIntegral_iff`](../../CatLib/TensorCategory/Crossed/ModularGauging.lean) show that equality detects faithfulness and that weak integrality passes in both directions.

The reverse implication uses [algebraic integrality of the sum of squared FP dimensions](../../CatLib/FusionCategory/Dimension/WeakIntegralityIndex.lean). The dimension proofs need an algebraically closed field with invertible group order and no crossed braiding. They start after choosing the extension and action. The obstruction theory, center decomposition, central charge and Witt-class claims require further results.
