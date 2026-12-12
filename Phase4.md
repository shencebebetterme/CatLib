# Categorical Morita theory

Take fusion categories over an algebraically closed field of characteristic
zero. Module categories in the duality statements are nonzero, finite,
semisimple and indecomposable. A module functor carries a coherent isomorphism
`X ⊙ F(m) ≅ F(X ⊙ m)`. An equivalence of centers in these statements is
linear, strong monoidal and braided.

## Dependencies

| Construction | Mathematical prerequisites |
| --- | --- |
| Dual fusion category and double duality | Module transformations, adjoints with compatible lineators, reconstruction by internal algebras |
| Relative Deligne product | Bilinear right-exact functors with balanced action isomorphisms and their transformations |
| Invertible bimodule categories | Relative tensor product, its associativity and regular units |
| Full center and center equivalence | Drinfeld center, universal central maps into algebras, transport across invertible bimodule categories |
| Brauer–Picard group | Invertible bimodule categories up to equivalence, composition of central equivalences |

## Statements and status

1. **Module functors and transformations.** The category `Fun_C(M,N)` and its
   full subcategory of right-exact linear functors exist. Evaluation gives
   `Fun_C(C,M) ≌ M` for every left action. [Module functors](results/Algebras/CategoricalMoritaTheory.lean)
2. **Dual category.** `DualModuleCategory C M k` has the right-exact linear
   module endofunctors as objects, with tensor `F ⊗ G = F ∘ G`.
   For the regular module, `X ↦ (− ⊗ X)` is a linear strong monoidal
   equivalence from the reverse tensor category to the dual. This proves
   categorical Morita reflexivity over any field. Conjugation by a linear
   module equivalence `T : M ≃ N` identifies their duals as linear tensor
   categories by `F ↦ T ∘ F ∘ T⁻¹`. For arbitrary internal
   algebras in a rigid linear abelian monoidal category, bimodules present
   the entire functor category `Fun_C(C_A,C_B)`. Evaluation at `A_A`
   is inverse to `P ↦ (− ⊗_A P)`, and each component
   `M ⊗_A F(A_A) ≅ F(M)` intertwines the ambient action. The relative
   tensor associator identifies consecutive functors with tensoring by
   `P ⊗_B Q`. For endobimodules this makes Eilenberg–Watts a tensor equivalence.
   [Composition](CatLib/TensorCategory/Module/BimoduleComposition.lean),
   [Conjugation](CatLib/TensorCategory/Module/MoritaTransport.lean),
   [bimodule equivalence](CatLib/TensorCategory/Module/BimoduleEquivalence.lean),
   [regular dual](CatLib/TensorCategory/Module/RegularDual.lean),
   [EGNO, Proposition 7.11.1](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=171).
3. **Fusion of the dual.** The regular dual is fusion over any field, with
   the given composition tensor and pointwise linear structure. For every
   nonzero indecomposable semisimple module category over an algebraically
   closed field, the scalar map `k → End(𝟙_{C*_M})` is an algebra
   isomorphism. For every finite semisimple module category over a rigid
   acting category, the dual is rigid. The two adjoints of each endofunctor
   carry mate lineators, and their units and counits are module transformations.
   This works over any field and allows decomposable module categories.
   Reconstruction and Eilenberg–Watts make the general dual finite
   multitensor over any field. Indeed, for any internal algebras `A,B`,
   the category of bimodules is finite abelian. Free algebras on projective
   generators give projective generators for the two action monads.
   Over an algebraically closed field the dual of a nonzero indecomposable
   module category is consequently finite tensor in every characteristic.
   For a separable algebra `A` the dual of `C_A` is multifusion over any
   field. Over an algebraically closed field it is fusion if `C_A` is
   nonzero and indecomposable. The proof identifies endofunctors with left
   `A`-actions in `C_A` and derives semisimplicity from separability.
   Conversely, semisimplicity makes the regular bimodule projective, so
   multiplication `A ⊗ A ↠ A` splits as a bimodule map. Thus separability
   is equivalent to semisimplicity of the dual and is invariant under
   linear module equivalences `C_A ≃ C_B` in every characteristic.
   For the action tensor functor `L(X)(m) = X ⊙ m` on a split finite
   semisimple category, a left adjoint represents `X ↦ Nat(P,L(X))`.
   In general the two projection formulas for a tensor functor `F`
   lift its left adjoint to `Z_F(D) → Z(C)` when the source is rigid.
   If the central map `𝟙 → I(𝟙)` splits, an underlying split mono
   with right-dualizable source has a retraction in the relative center.
   [Adjoint to the action](CatLib/TensorCategory/Module/LinearActionEnd.lean),
   [relative center splitting](CatLib/TensorCategory/Module/RelativeCenterAdjoint.lean).
   In characteristic zero the center is fusion and its induction unit splits.
   To apply this to the dual, for each simple `s` test a mono `f : P → Q`
   with the rank-one endofunctor `R_s(n) = [s,n] ⊙ s`. The summand
   `𝟙 ↪ [s,s]` detects monicity of `f_s`. The retractions at the simples
   extend to an ordinary natural retraction, and the relative center yields
   an equivariant one. Thus the dual is multifusion for every finite
   semisimple module category and fusion for every nonzero indecomposable one.
   [Semisimple duals](CatLib/FusionCategory/SemisimpleDual.lean),
   [pointwise monomorphisms](CatLib/TensorCategory/Module/DualEvaluationMono.lean).
   [Finite tensor duals](CatLib/FusionCategory/FiniteDual.lean),
   [separable algebra duals](CatLib/FusionCategory/AlgebraModuleDual.lean),
   [Adjoint duals](CatLib/TensorCategory/Module/DualRigidity.lean),
   [Regular dual fusion](CatLib/FusionCategory/RegularDual.lean),
   [endomorphisms of the unit](CatLib/FusionCategory/DualUnit.lean).
4. **Morita invariance of dimension.** Categorically Morita equivalent fusion
   categories over an algebraically closed field satisfy `FPdim(C) = FPdim(D)`
   in every characteristic. The witness and the acting category have Hom
   spaces in the same universe. An exact Morita witness is nonzero and
   finite semisimple. Its action is indecomposable because a proper nonempty
   stable set of simples would give a nonscalar projector on the identity
   module functor. Reconstruction presents the witness as `C_A`. Conjugation
   transports its dual comparison to this presentation, where evaluation
   and free bimodule induction give the dimension equality.
   [Witness structure](CatLib/FusionCategory/MoritaWitness.lean),
   [Morita dimension comparison](CatLib/FusionCategory/Dimension/Morita.lean),
   [Dual dimensions](CatLib/FusionCategory/Dimension/AlgebraModuleDual.lean),
   [center dimensions](CatLib/FusionCategory/Center/EquivalentDimensions.lean).
5. **Relative Deligne product.** Construct `M ⊠_D N` representing balanced
   right-exact bilinear functors out of a right and a left `D`-module category.
   The universal property includes balanced natural transformations. CatLib
   constructs the regular right unit `M ⊠_D D ≃ M` for a right-exact
   bilinear action. The extension evaluates a balanced functor at the unit,
   `m ↦ B(m,𝟙)`. The comparison between any two models is a linear
   equivalence identifying their exterior bifunctors as balanced functors.
   Right-exact module functors induce `F ⊠_D G`, with a balanced comparison
   on exterior objects and a functorial action `α_m ⊠ β_n` on pairs of
   module transformations.
   [Relative product of functors](CatLib/TensorCategory/Module/RelativeDeligneFunctor.lean).
   For any algebra `A` and a left action right exact and linear in both
   arguments, the exterior action realizes `{}_A C ⊠_C N ≃ {}_A N`
   when `A ⊗ (−)` is right exact. The extension sends an action `a : A·n → n`
   to the coequalizer of `H(a)` and multiplication on `H(n) = B(A,n)`.
   In particular `{}_A C ⊠_C C_B ≃ {}_A C_B` for algebras in a rigid
   linear abelian tensor category.
   Over a fusion category, every finite semisimple right module category
   admits a linear presentation `M ≃ {}_A C` by reconstruction in the
   reverse tensor category. Consequently `{}_A N` realizes `M ⊠_C N`
   for every linear left module category `N`. The comparison transports
   balanced transformations as well as the exterior functor.
   Over an algebraically closed field of characteristic zero, semisimplicity
   of `C_A` implies semisimplicity of its dual and hence separability of
   `A`. Reversing tensor order gives the criterion for `{}_A C`. Thus if
   both factors are finite semisimple, the representing category `{}_A N`
   and every equivalent realization of the product are finite semisimple.
   [Semisimplicity of relative products](CatLib/FusionCategory/SemisimpleRelativeDeligne.lean).
   [Semisimple relative product](CatLib/FusionCategory/RelativeDeligne.lean),
   [transport](CatLib/TensorCategory/Module/RelativeDeligneTransport.lean),
   [Algebra module product](CatLib/TensorCategory/Module/RelativeDeligneAlgebra.lean),
   [Regular product](CatLib/TensorCategory/Module/RelativeDeligneRegular.lean),
   [Douglas, Schommer-Pries and Snyder, §3](https://arxiv.org/abs/1406.4204).
6. **Invertible bimodule categories.** Construct `(C,D)`-bimodule categories
   `M` admitting an inverse `N` with `M ⊠_D N ≃ C` and `N ⊠_C M ≃ D` as
   bimodule categories. The right translations `R_Y` form a monoidal
   family of left module endofunctors. Every Morita comparison gives its
   witness these commuting actions. CatLib defines inverse pairs through
   universal balanced products equipped with both outer actions and proves
   the right unit law `{}_C M ⊠_D D_D ≃ {}_C M_D` for every bimodule with
   separately right-exact bilinear right action. Its outer lineators are
   the given interchange and the right associator. In particular the
   regular bimodule is its own inverse. Constructing inverses for
   general Morita witnesses remains open.
   [Commuting actions](CatLib/TensorCategory/Module/BimoduleCategory.lean),
   [inverse bimodule categories](CatLib/TensorCategory/Module/InvertibleBimoduleCategory.lean).
7. **Double duality.** The dual acts on `M` by `F ⊙ m = F(m)`. The canonical
   linear strong monoidal functor `C → (C*_M)*_M` sends `X` to `X ⊙ (−)`.
   Its lineator at `F` is the inverse of the lineator of `F`. This functor
   is an equivalence for every nonzero semisimple module category over a
   fusion category, over any field. Fix a nonzero object `s`. Commutation
   with `n ↦ [s,n] ⊙ t` recovers a map of translations from its component
   at `s`, and exhibits each double-dual object `F` as a retract of
   translation by `[s,F(s)]`. Idempotents split in `C`.
   [Double duality](CatLib/FusionCategory/DoubleDual.lean),
   [rank-one functors](CatLib/TensorCategory/Module/DoubleDualDensity.lean).
8. **Full center.** The equalizer of the two transposed actions on central
   induction represents maps into `A` commuting with the half-braiding. Its
   multiplication is commutative in `Z(C)`. Equivalent module categories
   have isomorphic full centers as commutative algebras in `Z(C)`. This
   also applies to algebras related by mutually inverse bimodules.
   [Morita invariance](CatLib/TensorCategory/Module/FullCenterMorita.lean),
   [construction](CatLib/FusionCategory/Center/FullCenter.lean),
   [universal property](CatLib/TensorCategory/Module/FullCenter.lean). The
   definition is due to Davydov, [*Centre of an algebra*, §4](https://arxiv.org/abs/0908.1250).
9. **Center criterion.** Over an algebraically closed field of characteristic
   zero, `C ∼ B ↔ Z(C) ≃ᵇʳ Z(B)`.
   [Morita criterion](CatLib/FusionCategory/Center/MoritaCriterion.lean).
   A linear tensor equivalence `F : C ≃ D` induces a
   braided equivalence `Z(C) ≃ Z(D)`. Its crossing on `F(X),F(S)` is the
   image of the original crossing conjugated by the tensorators of `F`.
   The same equivalence makes `C` and `D` Morita equivalent using the regular
   module. For every exact Morita witness between fusion categories over a
   field, central translation identifies `Z(C)` with the reverse braiding
   on the center of the dual. Applying the same construction to the regular
   module of `B` yields a linear braided equivalence `Z(C) ≃ Z(B)`.
   For the converse, central induction constructs the connected commutative
   algebra `L = I_B(𝟙)` of `Z(B)`. It gives the module equivalence
   `B ≃ Z(B)_L`. This is a tensor equivalence for the negative crossing.
   Its tensorator is induced by the adjoint of `ε_X ⊗ ε_Y`. On `X = UZ`
   the free-module projection formula makes it invertible, and every `X`
   is a retract of `UI(X)`. In characteristic zero, `L` is Lagrangian. The regular
   right module corresponds to the simple unit of `B`. The nonzero global
   dimension of `B` gives a nonzero Drinfeld trace on `L`, so its
   Frobenius pairing yields a bimodule section of multiplication. Finally
   `FPdim(L)² = FPdim(Z(B))`. Any braided center equivalence
   `E : Z(B) ≃ Z(C)` transports this Lagrangian algebra to `Z(C)`, and
   its category of right modules is linearly tensor equivalent to `B` by
   `V ↦ E(I_B(V))`. The change of center along `E` preserves relative
   tensor products, for either choice of crossing, by preservation of the
   balancing coequalizer. Forgetting the half-braiding of `L` preserves
   its separability section. Thus `C_{U(L)}` is a finite semisimple exact
   module category over `C`. The regular module has a simple constituent
   `s`. Simples occurring as quotients `X ⊙ s ↠ t` form an orbit by rigidity.
   The objects supported on this orbit form a nonzero indecomposable finite
   semisimple linear module category.
   [Module components](CatLib/FusionCategory/ModuleComponent.lean),
   [Underlying central algebra modules](CatLib/FusionCategory/Center/UnderlyingModules.lean),
   [Canonical tensor equivalence](CatLib/FusionCategory/Center/InducedModuleEquivalence.lean),
   [Braided change of base](CatLib/TensorCategory/Condensation/BraidedBaseChange.lean).
   For a nonzero indecomposable finite semisimple module category `M`,
   double duality and the center square formula give `FPdim(C*_M) = FPdim(C)`.
   Given a dominant tensor comparison `B^rev → C*_M`, equality of the
   center dimensions makes the comparison a tensor equivalence. Every object
   in the dual is an equivariant retract of a central translation, by the
   split induction counit in the dual and the equivalence of centers.
   Dominance thus follows once all central translations lie in the image.
   [Generation by central translations](CatLib/FusionCategory/Center/CentralTranslationDominance.lean).
   On the full category `C_{U(L)}`, the tensor comparison sends `Y ∈ B` to
   tensoring by the bimodule `U E I_B(Y)` with its negative left action.
   A free central module `Z ⊗ L` represents translation by `Z`. Separability
   makes the action of every central module a retract of such a translation,
   so it preserves the orbit. Restricting functors and their lineators to
   the component yields the dominant tensor functor and hence the Morita
   witness.
   [Free central action](CatLib/TensorCategory/Condensation/CentralBimodules.lean),
   [restriction to the component](CatLib/FusionCategory/Center/OrbitMorita.lean),
   [Comparison on all modules](CatLib/FusionCategory/Center/UnderlyingBimodules.lean),
   [bimodule base change](CatLib/TensorCategory/Module/BimoduleBaseChange.lean).
   [Recognition by dominance](CatLib/FusionCategory/Center/DominantMorita.lean),
   [dominant tensor functors](CatLib/FusionCategory/Dimension/Dominant.lean).
   [Canonical Lagrangian algebra](CatLib/FusionCategory/Center/CanonicalLagrangian.lean),
   [transport across centers](CatLib/FusionCategory/Center/LagrangianTransport.lean),
   [separability criterion](CatLib/FusionCategory/FrobeniusSeparability.lean),
   [reconstruction](CatLib/FusionCategory/Center/CanonicalAlgebra.lean),
   [Morita invariance of the center](CatLib/FusionCategory/Center/Morita.lean),
   [central action and double duality](CatLib/TensorCategory/Module/DualCenterComparison.lean),
   [Center transport](CatLib/CategoryTheory/Monoidal/RelativeCenterTransport.lean),
   [regular Morita comparison](CatLib/TensorCategory/Module/MoritaTensorEquivalence.lean).
10. **Brauer–Picard group.** CatLib constructs the equivalence classes of
    invertible `(C,D)`-bimodule categories. The inverse pair realizes both
    regular categories by the universal balanced product. Two representatives
    have the same class exactly when there is a bimodule equivalence between
    them. The regular bimodule gives a distinguished class for `D = C`.
    [Relative products of classes](CatLib/FusionCategory/Morita/CenterMultiplication.lean) act multiplicatively on the center. [Independence of representatives](CatLib/FusionCategory/Morita/ProductRepresentatives.lean) lets one compute a specified product on any equivalent input and output bimodules. [Phase 6](Phase6.md) uses this relation for classifying extensions. Existence of arbitrary such products and the group laws on all classes remain open.
    [Bimodule classes](CatLib/FusionCategory/Morita/InvertibleClasses.lean),
    [bimodule functors and transformations](CatLib/TensorCategory/Module/BimoduleFunctors.lean).
11. **Brauer–Picard isomorphism.** The central action induces
    `BrPic(C) ≅ Autᵇʳ(Z(C))`, where autoequivalences are taken up to braided
    monoidal natural isomorphism. CatLib constructs the target group for
    every linear braided monoidal category. Its inverse uses the adjoint
    monoidal quasi-inverse; equality detects precisely monoidal natural
    isomorphism. [Center transport](CatLib/FusionCategory/Morita/CentralAction.lean) is defined on all invertible bimodule classes. The [translation comparison](CatLib/FusionCategory/Morita/CenterTranslation.lean) characterizes the resulting equivalence by `Z • m ≅ m • F(Z)`. Its bijectivity on classes remains open.
    [Braided autoequivalence group](CatLib/TensorCategory/BraidedAutoequivalence.lean).

[Selected declarations](results/Algebras/CategoricalMoritaTheory.lean) · [Standalone client](Tests/CategoricalMorita.lean).
See Etingof, Gelaki, Nikshych and Ostrik, [*Tensor Categories*, §§7.12–7.16](https://math.mit.edu/~etingof/egnobookfinal.pdf),
and Etingof, Nikshych and Ostrik, [*Fusion categories and homotopy theory*, Theorem 1.1](https://arxiv.org/abs/0909.3140).
