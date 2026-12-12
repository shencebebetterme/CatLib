# Anyon condensation

Write `C_A` for right modules over an internal algebra and `C_A⁰` for local
right modules. The fusion and local-braiding constructions use the existing
tensor product, scalar action and category of internal modules. The fusion
construction works over CatLib's general ground field. For the dimension and
nondegeneracy targets below, take the ground field to be algebraically closed
of characteristic zero unless a declaration has weaker hypotheses.

## Dependencies

| Construction | Mathematical prerequisites |
| --- | --- |
| Tensor product in `C_A` | Commutative algebra, braiding, balanced coequalizers preserved by tensoring |
| Fusion structure | Free induction is strong monoidal, duals split along retracts, separability, finite semisimplicity, connectedness |
| Local braiding | Equality of the two induced left actions, closure under tensor, descent of the two ambient crossings |
| Balanced twist | Local braiding and an ambient twist with `θ_A = id` |
| Ribbon structure | Balanced twist, simple projective local unit, nonzero form `A → 𝟙`, ribbon duality tested on ambient pairings |
| Dimensions of right modules | Free-forgetful adjunction, transitivity on module simples, proportionality of positive module dimensions |
| Center decomposition | Central induction from `C` to `Z(C_A)`, identification of its Müger centralizer, Phase 1 decomposition |
| Lagrangian criterion | Nondegeneracy of `C`, local dimension formula, classification of fusion categories of dimension one |
| Sequential condensation | Descent and lifting of multiplication through `⊗_A`, transitivity of relative tensor product |
| Unitary condensation | Normalized dagger Frobenius algebra, compatible module actions, orthogonal splittings of tensor quotients |

## Statements and status

1. **Fusion structure.** For connected étale `A` in braided fusion `C`, the
   actual category `C_A` with unit `(A,μ)` and relative tensor is fusion.
   Free induction identifies `F(X) ⊗_A M ≅ X ⊙ M`. [Fusion structure](CatLib/TensorCategory/Condensation/Fusion.lean)
2. **Local modules.** For a commutative algebra, the equation
   `ρ ∘ c_{A,M} ∘ c_{M,A} = ρ` defines a full braided monoidal subcategory.
   The braiding is characterized by `c̄ ∘ q = q ∘ c` on ambient tensor products.
   For connected étale `A` over an algebraically closed field, these same
   modules and crossings form a braided fusion category. Locality is detected
   on simple constituents. [Local braiding](CatLib/TensorCategory/Condensation/LocalBraiding.lean),
   [braided fusion structure](CatLib/FusionCategory/LocalModuleFusion.lean).
3. **Ribbon and unitary structures.** A balanced twist with `θ_A = id` descends.
   For connected étale `A` over an algebraically closed field, an ambient
   ribbon twist induces a ribbon structure on `C_A⁰` with `θ_{Mᘁ} = (θ_M)ᘁ`.
   For a commutative normalized Q-system with unitary ambient braiding, the
   balanced idempotent on two dagger modules satisfies `p² = p = p†`. Its
   orthogonal image represents the underlying relative tensor product, and
   the local crossing satisfies `c̄† = c̄⁻¹` between these orthogonal images.
   The dagger modules and their local subcategory inherit C*-structures.
   Their Hom norms equal the ambient norms and `f†f` has a positive square
   root in the algebra of intertwiners. For a connected commutative normalized
   Q-system in a unitary fusion category with unitary braiding, every module
   admits a dagger realization. The coisometric balanced quotients give
   unitary fusion realizations of both `C_A` and `C_A⁰`. The local braiding
   is unitary in this realization.
   [Unitary fusion structures](CatLib/FusionCategory/UnitaryCondensation.lean),
   [C*-module categories](CatLib/TensorCategory/Condensation/CStarModules.lean),
   [Orthogonal tensors and crossings](CatLib/TensorCategory/Condensation/OrthogonalTensor.lean),
   [ribbon construction](CatLib/FusionCategory/LocalModuleRibbon.lean),
   [Kirillov and Ostrik, §3](https://arxiv.org/abs/math/0101219).
4. **Module dimension.** Over an algebraically closed field,
   `FPdim_C(UM) = FPdim_C(A) FPdim_{C_A}(M)` for every module. Summation
   gives `FPdim(C_A) = FPdim(C) / FPdim_C(A)`. [Dimension formulas](CatLib/FusionCategory/Dimension/Condensation.lean)
5. **Local nondegeneracy.** For nondegenerate `C`, the transparent local modules
   are precisely sums of the regular module `A_A`. This follows by identifying
   the local image and its double centralizer inside the nondegenerate center.
   [Local nondegeneracy](CatLib/FusionCategory/Dimension/LocalGlobal.lean)
6. **Local dimension.** For nondegenerate `C`,
   `FPdim(C_A⁰) · FPdim_C(A)² = FPdim(C)`. The centralizer dimension formula in
   `Z(C_A)` gives the equality over an algebraically closed field of characteristic zero.
   For each local object CatLib proves
   `FPdim_C(UM) = FPdim_C(A) FPdim_{C_A⁰}(M)` over any algebraically
   closed field. [Global dimension](CatLib/FusionCategory/Dimension/LocalGlobal.lean),
   [object dimensions](CatLib/FusionCategory/Dimension/LocalModules.lean)
7. **Center decomposition.** For nondegenerate `C`, construct the braided
   equivalence `C ⊠ (C_A⁰)ʳᵉᵛ ≌ Z(C_A)` using the canonical central functors.
   DMNO uses the tensor `⊗₋` on all modules, induced by the left action
   `ρ_N ∘ c_{N,A}⁻¹`. The default tensor `⊗₊` uses `ρ_N ∘ c_{A,N}`.
   Both give fusion categories, and the two left actions agree on local
   modules. For `⊗₊`, local modules embed fully faithfully into the center
   by a braided tensor functor. Its half-braiding with every right module
   is determined by the ambient crossing on the tensor quotient. More generally,
   central descent gives a fully faithful functor from local modules over
   `A⁺ = (A,c_{A,-})` in `Z(C)` into `Z(C_A)`. Applying it to the free
   module on `X⁻ = (X,c_{-,X}⁻¹)` lifts ordinary free induction to the
   center by a tensor functor braided for the reverse crossing on `C`. For nondegenerate
   `C` and connected `A` this functor is fully faithful. Its Müger centralizer consists exactly of the objects in the
   essential image of local modules. This identification uses only left
   rigidity of the module category and the colimits used in its tensor.
   Multiplication of the two embeddings extends to the braided equivalence
   `Cʳᵉᵛ ⊠ C_A⁰ ≌ Z(C_A⁺)` for every model of the Deligne product. The comparison
   sends exterior products to the specified tensor products in the center.
   For `⊗₋`, the identity on local modules identifies the two quotients by
   `q₋ ≫ φ = q₊` and reverses the local crossing. This gives the stated
   equivalence `C ⊠ (C_A⁰)ʳᵉᵛ ≌ Z(C_A⁻)` with the original local modules.
   [Negative-convention equivalence](CatLib/FusionCategory/Center/NegativeCondensation.lean),
   [comparison on local modules](CatLib/TensorCategory/Condensation/ReverseLocal.lean),
   [Condensation factorization](CatLib/FusionCategory/Center/Condensation.lean),
   [Braided central induction](CatLib/TensorCategory/Condensation/CentralTensor.lean),
   [full faithfulness](CatLib/FusionCategory/CondensationInduction.lean),
   [Centralizer theorem](CatLib/TensorCategory/Condensation/InductionCentralizer.lean),
   [Central descent](CatLib/TensorCategory/Condensation/CentralDescent.lean),
   [central induction](CatLib/TensorCategory/Condensation/CentralInduction.lean),
   [Central embedding](CatLib/TensorCategory/Condensation/LocalCenter.lean),
   [Negative tensor convention](CatLib/TensorCategory/Condensation/ReverseTensor.lean)
8. **Lagrangian algebras.** A connected étale algebra is Lagrangian when
   `FPdim(A)² = FPdim(C)`. CatLib proves this is equivalent to
   `FPdim(C_A) = FPdim_C(A)`. For nondegenerate `C`, this is equivalent to
   every local module being a finite direct sum of the regular module `A_A`,
   or equivalently to `FPdim(C_A⁰) = 1`. The functor `M ↦ Hom_A(A,M)`
   gives a linear braided equivalence with finite-dimensional vector spaces,
   with tensorator induced by tensoring module maps over `A`. Conversely,
   the existence of such an equivalence implies that `A` is Lagrangian.
   [Vector space equivalence](CatLib/FusionCategory/LagrangianModules.lean),
   [local dimension criterion](CatLib/FusionCategory/Dimension/LocalGlobal.lean).
9. **Sequential condensation.** Connected étale algebras in `C_A⁰` correspond
   to connected étale algebras `B` in `C` equipped with an algebra map
   `A → B`, with morphisms over `A`. The iterated local module category is
   braided equivalent to `C_B⁰`. CatLib proves the equivalence for all
   commutative algebra objects, with inverse multiplication induced on
   `B ⊗_A B` by `μ_B`. It preserves and reflects connectedness.
   Over a separable base it preserves and reflects separability, so the
   equivalence restricts to connected étale algebras and all homomorphisms
   over `A`. For a connected étale tower over an algebraically closed field,
   flattening the two actions gives the braided tensor equivalence
   `(C_A⁰)_B⁰ ≌ C_{U(B)}⁰`. Its tensorator is induced by the two quotient
   maps, and equality of carrier FP dimensions makes it invertible.
   [Sequential condensation](CatLib/FusionCategory/SequentialCondensation.lean),
   [Connected étale correspondence](CatLib/FusionCategory/EtaleExtensions.lean),
   [extension equivalence](CatLib/TensorCategory/Condensation/ExtensionEquivalence.lean).
10. **Q-systems.** In the normalization `μ μ† = id`, a Q-system gives a
    separable Frobenius algebra. Commutativity and connectedness make it
    connected étale. Compatible modules form a dagger category and include
    all free modules. They are precisely the orthogonal summands of free modules,
    with the canonical inclusion of a compatible module given by `ρ_M†`.
    In a Hom-finite idempotent-complete monoidal C*-category, orthogonalizing
    the separability idempotent gives an isomorphism from any algebraic module
    to a dagger module. This also gives an equivalence on local modules.
    [Unitarization](CatLib/TensorCategory/Condensation/DaggerModuleEquivalence.lean),
    [Gui, §3](https://doi.org/10.1093/imrn/rnaa300),
    [Q-systems](CatLib/TensorCategory/Condensation/QSystem.lean),
    [orthogonal summands](CatLib/TensorCategory/Condensation/DaggerRetracts.lean).

[Selected declarations](results/Algebras/AnyonCondensation.lean) · [Standalone client](Tests/Condensation.lean).
Conventions and sources follow Davydov, Müger, Nikshych and Ostrik,
[*The Witt group of non-degenerate braided fusion categories*, §§3–4](https://arxiv.org/abs/1009.2117).
