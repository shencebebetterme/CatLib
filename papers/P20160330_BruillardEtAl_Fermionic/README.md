# Fermionic Modular Categories and the 16-fold Way

Paul Bruillard, Cesar Galindo, Tobias Hagge, Siu-Hung Ng, Julia Yael Plavnik, Eric C. Rowell and Zhenghan Wang · [arXiv:1603.09294v3](https://arxiv.org/abs/1603.09294v3) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/FermionicModular.lean)

## The fermionic quotient

[Theorem 2.6](../../CatLib/FusionCategory/Fermionic/Verlinde.lean) is proved directly for the unconfined sector. Over ℂ a [positive ribbon structure and a copy of sVec identifying the Müger center](../../CatLib/FusionCategory/Fermionic/SuperCenter.lean) suffice. A modular extension is unnecessary for the formula.

Write $D$ for the global dimension of this sector. The [premodular Gram formula](../../CatLib/FusionCategory/Fermionic/Premodular.lean) retains precisely the transparent constituents of a product with a dual. Here they are the unit and the fermion. Choose one simple in each two-element orbit and divide the corresponding S-block by $\sqrt{D/2}$. The resulting matrix is [unitary](../../CatLib/FusionCategory/Fermionic/Unitary.lean). The vacuum row in the denominator is the simple dimension divided by the same scale, even if the chosen lift of the vacuum is the fermion. The quotient multiplicity is the sum of the two output multiplicities. It is independent of all three lifts.

[Theorem 3.5](../../CatLib/FusionCategory/Fermionic/Orbits.lean) gives the S and T factorizations entrywise under an explicit reindexing. The reduced S-block is invertible. Pairing terms proves Corollary 3.6 for the positive and [inverse](../../CatLib/FusionCategory/Fermionic/Duality.lean) twists and gives vanishing of every odd positive Gauss sum.

## The split criterion

[Theorem 3.1](../../CatLib/FusionCategory/Fermionic/Four.lean) holds for linear braided embeddings over any algebraically closed field of characteristic zero. Given a minimal extension with its specified embedding, `split_criterion` proves the equivalence of the three conditions. The sector is braided equivalent to a Deligne product with sVec exactly when it contains a nondegenerate subcategory of half its dimension. Taking the centralizer in the extension produces a nondegenerate subcategory of dimension four containing the specified fermion. Conversely the centralizer of such a subcategory lands in the sector because centralizing the odd line suffices to centralize sVec. The [dimension argument](../../CatLib/FusionCategory/Fermionic/Split.lean) uses Frobenius–Perron dimensions, which agree with the paper’s positive dimensions in the unitary case.

## Unitary products

The [unitary Deligne product](../../CatLib/FusionCategory/Unitarity/Deligne.lean) uses the same associators, unitors and tensor product as the algebraic product. The dagger conjugate-transposes the outer matrix and takes adjoints in both factors on pure tensors. Orthogonal resolutions in each factor give a [faithful matrix realization](../../CatLib/CategoryTheory/Dagger/Deligne/Completion.lean), establishing positivity and the C*-identity.

## The sixteen Witt classes

The extension results use linear braided embeddings of complex braided fusion categories. Minimality means that the embedded category is the centralizer of its copy of sVec. Equivalently the ambient Frobenius–Perron dimension is twice that of the subcategory.

- [Theorem 3.13](../../CatLib/FusionCategory/Fermionic/Extension.lean) uses the order-two boson given by the pair of fermions, its connected étale algebra and free local induction. The [Hom calculation](../../CatLib/FusionCategory/Fermionic/Induction.lean) proves full faithfulness. [Repeated Ising shifts](../../CatLib/FusionCategory/Fermionic/Sixteen.lean) realize sixteen distinct Witt classes. The central charge calculation uses positive ribbons.
- [Theorem 3.14](../../CatLib/FusionCategory/Fermionic/Fiber.lean) follows by comparing two extensions directly. The right adjoint of the central tensor functor gives the [diagonal algebra](../../CatLib/FusionCategory/Fermionic/DiagonalAlgebra.lean) of their common subcategory. Condensing it in the product with the second braiding reversed leaves a [dimension-four representative with a fermion](../../CatLib/FusionCategory/Fermionic/Difference.lean). Its [charge is a sixteenth root of unity](../../CatLib/FusionCategory/Fermionic/ChargeBound.lean), and the charge determines its Witt class. Thus the actual set of realized classes is in bijection with `Fin 16`.

The [unitary version](../../CatLib/FusionCategory/Fermionic/UnitarySixteen.lean) starts with one minimal unitary modular extension. It constructs sixteen such extensions, and the bijection counts the realized Witt classes. The proof uses the following steps.

1. [Normalize the boson algebra](../../CatLib/FusionCategory/Unitarity/Boson.lean) by choosing the unitary part of its square isomorphism and rescaling the two summands by a positive operator. The two left translations are unitary. Taking adjoints of the associativity equation gives the [Frobenius equations](../../CatLib/TensorCategory/Condensation/UnitaryMultiplication.lean).
2. [Take local dagger modules](../../CatLib/FusionCategory/Fermionic/UnitaryExtension.lean). Their equivalence with the algebraic local modules preserves the embedding up to transport. Pseudo-unitarity passes through the product, condensation and braided equivalence.
3. [Recover the unitary ribbon and inclusion](../../CatLib/FusionCategory/Fermionic/UnitaryModels.lean). Reutter’s argument for fully faithful functors supplies a unitary inclusion up to monoidal isomorphism. The inclusion preserves the positive twist. Iterating with the [Hilbert realization of Ising](../../CatLib/FusionCategory/Fermionic/UnitaryIsing.lean) realizes every class.

For [Theorem 3.16](../../CatLib/FusionCategory/Fermionic/EvenClosures.lean), start with the Hilbert realization of SU(2) at level `4m+2`. Orthogonality against the last S-matrix row shows the even sector has half the total dimension. Its image under the inverse equivalence with the Hilbert model inherits a unitary structure. This supplies a single unitary model of PSU(2) for all sixteen closures, including level two.

At level two the even sector has dimension two, so the transparent sVec embedding is an equivalence. [Proposition 3.11 and the final assertion of Theorem 3.16](../../CatLib/FusionCategory/Fermionic/LevelTwo.lean) count **ribbon equivalence classes**. The representatives are indexed by the sixteen powers of the primitive Ising charge. At nontrivial charge, anisotropic uniqueness suffices. At charge one, both remaining twists equal one by the Gauss sum. The category is pointed, and the [Klein four form](../../CatLib/FusionCategory/Fermionic/Klein.lean) with a single fermion determines its [braided equivalence class](../../CatLib/FusionCategory/Fermionic/FourEquivalence.lean). Such equivalences preserve the positive ribbon and admit unitary replacements. The construction does not use the SO(N) level-one names to identify the representatives.

For [Corollary 3.12](../../CatLib/FusionCategory/Fermionic/SplitClosures.lean), take the Deligne products of the modular factor with these sixteen categories. Conversely, in any closure the centralizer of the modular factor has dimension four, and the inclusion reflects the fermion. This proves the count up to braided equivalence for split categories. With unitary structures and positive ribbon on the modular factor, the products give unitary representatives, and the equivalences respect positive twists.

In general the count assumes one minimal extension. It does not establish existence for every super-modular category or classify extensions up to equivalence over the base. Conjecture 3.9 is outside this claim. The reader also leaves out the theta subgroup representation, twisted-double examples and the explicit zested families.
