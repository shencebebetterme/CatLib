module

public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.TensorCategory.Module.RelativeDeligneExact
public import CatLib.FusionCategory.Center.FullCenter
public import CatLib.TensorCategory.Module.FullCenterMorita
public import CatLib.FusionCategory.Center.NegativeGaussSum
public import CatLib.FusionCategory.Center.LocalDescent
public import CatLib.FusionCategory.LocalModuleModularity
public import CatLib.Witt
public import CatLib.FusionCategory.Witt.PointedCenterCriterion
public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence
public import CatLib.Models.GradedVec.Twist.DoubleSubcategoryOrder
public import CatLib.Models.GradedVec.Twist.EtaleFullCenter
public import CatLib.Models.GradedVec.Twist.EtaleLocalCenter
public import CatLib.FusionCategory.Center.NegativeCondensation
public import CatLib.TensorCategory.Condensation.CentralInduction

/-! # Papers 14–26. Module categories, centers and condensation

The accompanying `Morita.md` links the editions and specifies the restrictions.
Write `C_A` for right modules over `A`, `C_A⁰` for local modules, and `Z(C)`
for the braided center. The theorem numbers refer to the linked versions.
-/

open CatLib

/-! ## 14. Ostrik. Module categories, weak Hopf algebras and modular invariants -/

-- Theorem 1. Internal Hom out of a simple gives the equivalence
-- `m ↦ [i,m]` to modules for the connected separable algebra `[i,i]`.
#check ModuleInternalHom.reconstructionFromSimple
#check ModuleInternalHom.indecomposable_iff_connected_presentation

/-! ## 15. Douglas–Schommer-Pries–Snyder. The balanced tensor product -/

-- Theorem 3.3 (1)–(3). The finite product is realized by bimodules.
-- The universal pairing is exact in each variable.
#check RelativeDeligneTensorProduct.exists_finite_bimoduleModel
#check LeftActionModules.bimoduleComparison
#check RelativeDeligneTensorProduct.finiteAbelian
#check RelativeDeligneTensorProduct.exterior_biexact

/-! ## 16. Davydov. Centre of an algebra -/

-- Proposition 4.1 and Corollary 6.3. The universal central map defines
-- a commutative algebra in the center, invariant under module equivalence.
#check FullCenter.ofFusion
#check FullCenter.homEquiv
#check FullCenter.moritaAlgebraIso
#check FullCenter.algebraIso_of_morita

/-! ## 17. Müger. From subfactors to categories and topology II -/

-- Theorem 1.2. The spherical center is modular, with
-- `dim Z(C) = dim(C) ^ 2` and `τ⁺(Z(C)) = τ⁻(Z(C)) = dim(C)`.
#check SphericalFusionCategory.modularCenterOver
#check FusionCenter.center_ribbon_globalDimension_square_over
#check FusionCenter.center_gaussSums

/-! ## 18. Schauenburg. The monoidal center construction and bimodules -/

-- Corollary 4.5 for positive lifts. Descend the half-braiding of a local
-- `A⁺`-module over the balancing quotient to obtain `Z(C)⁰_{A⁺} ≃ᵇʳ Z(C_A)`.
#check CentralCondensation.centralAlgebra_connectedEtale
#check CentralCondensation.localCenterEquivalence

/-! ## 19. Kirillov–Ostrik. A q-analog of the McKay correspondence -/

-- Theorems 4.1 and 4.5. A twist-free connected étale algebra gives
-- modular local modules. Their restriction matrix satisfies `T * B = B * T₀`.
#check LocalModules.twist_restriction_matrix
#check LocalModules.modular
#check LocalModules.globalFPDim
#check Witt.charge_local

/-! ## 20. Davydov–Müger–Nikshych–Ostrik. The Witt group -/

-- Theorem 5.13. A Witt class has a completely anisotropic representative,
-- unique up to linear braided equivalence.
#check Witt.condensation
#check Witt.exists_anisotropic_reduction
#check Witt.exists_unique_anisotropic
#check Witt.class_eq_iff_stablyEquivalent

/-! ## 21. Davydov–Nikshych–Ostrik. Structure of the Witt group -/

-- Proposition 5.13. Passing to `C ⊠ sVec` is additive on Witt classes.
-- Minimal extensions determine the image and give classes in the kernel.
#check SuperWitt.baseChange
#check SuperWitt.baseChange_classOf
#check SuperWitt.baseChange_of_minimalExtension
#check SuperWitt.baseChange_eq_zero_of_fpDim_four

/-! ## 22. Drinfeld–Gelaki–Nikshych–Ostrik. On braided fusion categories I -/

-- Theorem 4.64. A self-centralizing copy of `Rep(G)` detects exactly
-- the braided centers of pointed fusion categories.
#check lagrangianRepresentation_iff_pointedCenter

/-! ## 23. Gelaki–Naidu–Nikshych. Centers of graded fusion categories -/

-- Corollary 3.7. For a faithful grading, de-equivariantize the centralizer
-- of `Rep(G)` in `Z(C)` to recover the center of the neutral component.
#check FusionGrading.neutralCarriers_essImage_iff_centralizes
#check FusionGrading.neutralCenterEquivalence

/-! ## 24. Naidu–Nikshych–Witherspoon. Subcategories of twisted doubles -/

-- Theorem 5.11, Lemma 5.10, Propositions 6.1 and 6.5(i).
-- A triple `(K,H,B)` describes the fluxes, scalar subgroup and scalar action.
-- Centralization swaps `K` and `H` and takes the inverse transpose of `B`.
#check TwistedDouble.subcategoryClassification
#check TwistedDouble.subcategoryClassification_iff
#check TwistedDouble.subcategoryClassification_centralizer
#check TwistedDouble.subcategoryClassification_le_iff
#check TwistedDouble.subcategoryClassification_symmetric_iff

/-! ## 25. Davydov–Simmons. Lagrangian algebras in group-theoretical categories -/

-- Theorem 2.19, Corollary 2.21 and Theorem 3.2. A full support datum
-- gives a Lagrangian algebra and identifies it with a subgroup full center.
#check TwistedGradedVec.connectedEtale_iff_datum
#check TwistedGradedVec.lagrangian_iff_fullSupport
#check TwistedEtaleDatum.fullSupportIsoFullCenter
#check TwistedGradedVec.connectedEtale_condensation

/-! ## 26. Kong. Anyon condensation and tensor categories -/

-- Theorem 2.15 and addendum. Given the algebra, free induction
-- and local modules account for the two bulk factors of the wall center.
#check RightModules.freeMonoidal
#check LocalModules.centerEmbedding
#check CentralCondensation.inductionForgetIso
#check CentralCondensation.negativeCenterFactorization
