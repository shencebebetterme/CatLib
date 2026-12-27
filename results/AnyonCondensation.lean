/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:24:25 +08:00
-/
module

public import CatLib.FusionCategory.Condensation

/-! # Condensation by a commutative algebra

For a commutative algebra `A`, the tensor unit of `C_A` is the regular module.
The tensor product represents balanced arrows from the ambient tensor product.
-/

open CatLib

#check RightModules.monoidal
#check RightModules.tensorQuotient
#check RightModules.tensorDesc
#check RightModules.tensorQuotient_desc

/-! A braided equivalence induces tensor equivalences `C_A ≃ D_{F(A)}` for each
choice of crossing in the definition of the relative tensor product. -/

#check RightModules.mapAlgebraMonoidal
#check RightModules.mapAlgebraNegativeMonoidal

/-! A separable algebra in a fusion category has a finite semisimple module
category. Connectedness gives `dimₖ End_A(A) = 1`, hence a simple tensor unit. -/

#check RightModules.semisimple_of_fusion
#check RightModules.finiteAbelian_of_separable
#check RightModules.unitEndLinearEquiv
#check RightModules.simple_unit
#check RightModules.freeTensorIso
#check RightModules.freeMonoidal
#check RightModules.fusion
#check RightModules.negativeFusion

/-! Over an algebraically closed field, `FPdim_C(UM) = FPdim_C(A) FPdim_{C_A}(M)`.
Summing over the simple modules gives `FPdim(C_A) = FPdim(C) / FPdim(A)`. -/

#check RightModules.fpDim_carrier
#check RightModules.globalFPDim
#check IsLagrangianAlgebra
#check isLagrangianAlgebra_iff_module_dimension

/-! A local action satisfies `ρ ∘ c_{A,M} ∘ c_{M,A} = ρ`. On these modules
the ambient braiding descends to the balanced quotient. If `θ_A = id`, the
ambient twist gives a balanced twist on `C_A⁰`. -/

#check IsLocalModule
#check LocalModules
#check LocalModules.braided
#check LocalModules.braidedFusion
#check LocalModules.fpDim_carrier
#check LocalModules.quotient_braiding
#check LocalModules.twist
#check LocalModules.ribbon
#check LocalModules.premodular

/-! For a twist-free connected étale algebra the ribbon dimension is nonzero.
It scales the object dimensions and both Gauss sums. Restriction and
projected induction intertwine both normalized generators. -/

#check IsConnectedEtaleAlgebraObject.pivotalDimension_ne_zero
#check RightModules.ribbonTrace_twist_eq_zero_of_not_local
#check LocalModules.ribbonScalarDim_eq_div
#check LocalModules.sMatrix_restriction_over
#check LocalModules.modularData
#check LocalModules.normalized_modular_action

/-! In nondegenerate `C`, local modules are nondegenerate and
`FPdim(C_A⁰) = FPdim(C) / FPdim(A)²`. Lagrangian algebras are exactly those for which
every local module is a finite direct sum of the regular module. -/

#check LocalModules.nondegenerate
#check LocalModules.globalFPDim
#check isLagrangianAlgebra_iff_local_units

/-! For Lagrangian `A`, the braided equivalence `C_A⁰ ≌ Vec_k` sends a local
module `M` to the space of module maps `Hom_A(A,M)`. -/

#check LocalModules.lagrangianEquivalence
#check LocalModules.lagrangianEquivalenceBraided
#check isLagrangianAlgebra_iff_local_vec

/-! For the positive tensor product, the local crossing with every right module
gives a fully faithful braided tensor functor `C_A⁰ ⥤ Z(C_A)` when `C_A` is left rigid. -/

#check LocalModules.centerEmbedding
#check LocalModules.centerEmbeddingFullyFaithful
#check LocalModules.centerEmbeddingBraided

/-! If `A⁺ = (A,c_{A,-})`, descent gives a fully faithful functor
`Z(C)⁰_{A⁺} ⥤ Z(C_A)`. Applying it to the free module on `X⁻` lifts ordinary
free induction to the center. Free modules in `C` are local iff `X` centralizes `A`. -/

#check isLocalModule_free_iff
#check CentralCondensation.fullyFaithful
#check CentralCondensation.induction
#check CentralCondensation.inductionForgetIso
#check CentralCondensation.toCenterBraided
#check CentralCondensation.inductionBraided
#check CentralCondensation.inductionFullyFaithful

/-! A central right module belongs to the image of `C_A⁰` iff it centralizes
every induced object, so `(Ind(C))′ = im(C_A⁰)` in `Z(C_A)`. -/

#check CentralCondensation.local_essImage_iff

/-! For the positive relative tensor, the functor on exterior products
`X ⊠ M ↦ Ind(X) ⊗ J(M)` extends to `Cʳᵉᵛ ⊠ C_A⁰ ≌ Z(C_A⁺)`. -/

#check CentralCondensation.center_isDeligneProduct
#check CentralCondensation.centerFactorization
#check BraidedTensorFactorization.braidedEquivalence

/-! Taking intrinsic dimensions gives `dim(C) dim(C_A⁰) = dim(C_A)²`.
In particular, `(dim(C) / dim(C_A))² = dim(C)` characterizes Lagrangian algebras
without any choice of ribbon structure. -/

#check TensorCategory.IsDeligneProduct.globalDim_eq_mul
#check LocalModules.intrinsicDim
#check isLagrangianAlgebra_iff_intrinsicIndex
#check RightModules.intrinsicDim_mul_ribbonDim
#check RightModules.ribbonScalarDim_eq_index
#check LocalModules.intrinsicDim_mul_sq_ribbonDim
#check LocalModules.intrinsicIndex_iff_vec
#check LocalModules.vec_iff_unit_bicones

/-! With `⊗₋` on all modules, the decomposition is `C ⊠ (C_A⁰)ʳᵉᵛ ≌ Z(C_A⁻)`.
On local modules the canonical tensor comparison intertwines the two quotient maps. -/

#check LocalModules.reverseEquivalenceBraided
#check CentralCondensation.negativeCenterFactorization

/-! The unit of a commutative algebra in `C_A⁰` defines an ambient algebra
extension `A → B`. Multiplication by its image recovers the original action. -/

#check LocalModules.toExtensions
#check LocalModules.action_eq_extension
#check LocalModules.ofExtension
#check LocalModules.extensionEquivalence
#check LocalModules.fromExtension_connectedEtale
#check LocalModules.etaleExtensionEquivalence

/-! Condensing twice gives the braided equivalence `(C_A⁰)_B⁰ ≌ C_{U(B)}⁰`.
The underlying functor precomposes the second module action with the first quotient. -/

#check LocalModules.sequentialEquivalence
#check LocalModules.isIso_flattenTensorator
#check LocalModules.sequentialEquivalenceBraided
#check LocalModules.sequentialLinearEquivalence

/-! A normalized Q-system has `Δ = μ†` and `μ ∘ Δ = id_A`.
Its compatible modules form a dagger category containing all free modules. -/

#check IsNormalizedQSystem
#check IsNormalizedQSystem.connectedEtale
#check IsNormalizedQSystem.daggerModule
#check IsNormalizedQSystem.daggerModule_free
#check IsNormalizedQSystem.daggerModule_iff_free_daggerRetract
#check IsNormalizedQSystem.moduleCStar
#check IsNormalizedQSystem.localModuleCStar

/- Every algebraic module over a normalized Q-system admits a dagger realization.
For a connected commutative Q-system in a unitary fusion category with unitary
braiding, these realizations of `C_A` and `C_A⁰` are unitary fusion categories.
The local crossing satisfies `c̄† = c̄⁻¹`. -/
#check IsNormalizedQSystem.daggerEquivalence
#check IsNormalizedQSystem.localDaggerEquivalence
#check IsNormalizedQSystem.moduleUnitaryFusion
#check IsNormalizedQSystem.localUnitaryFusion
#check IsNormalizedQSystem.localBraiding_unitary

/-! The balanced tensor of dagger modules is the orthogonal summand cut out by
`p = (1 ⊗ λ_N) α (ρ_M† ⊗ 1)`. Local crossings restrict to unitary isomorphisms
of these summands. -/

#check IsNormalizedQSystem.orthogonalTensorIso
#check IsNormalizedQSystem.orthogonalBraiding_unitary
