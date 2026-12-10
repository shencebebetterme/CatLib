module

public import CatLib.Symmetry

/-! # Symmetry, reconstruction and gauging -/

/-! ## A coherent action and its equivariant objects -/

-- The tensorators of the functors `T g` are compatible with `T g ∘ T h ≅ T (g*h)`.
#check CatLib.CategoricalGroupAction
#check CatLib.MonoidalGroupAction
#check CatLib.TensorGroupAction
#check CatLib.IsBraidedGroupAction
#check CatLib.EquivariantObject
#check CatLib.EquivariantObject.forget
#check CatLib.EquivariantObject.rigid

-- Induction `X ↦ ⨁ g, T g X` is both adjoints of the forgetful functor.
-- For `|G| ≠ 0` in the ground field, averaging splits the counit.
#check CatLib.EquivariantObject.inductionAdjunction
#check CatLib.EquivariantObject.coinductionAdjunction
#check CatLib.EquivariantObject.fusion
#check CatLib.EquivariantObject.fpDim_induction
-- `FPdim(Cᴳ) = |G| * FPdim(C)`.
#check CatLib.EquivariantObject.globalFPDim

/-! ## Tannakian reconstruction and the function algebra -/

-- Reconstruction produces `G ≃ Aut⊗(F)` and a braided equivalence intertwining `F`
-- with the forgetful functor from `FDRep k G`.
#check CatLib.IsTannakian
#check CatLib.Tannaka.reconstruct
#check CatLib.isTannakian_iff_exists_fdRep
-- For a super fiber functor over `ℂ`, parity reconstructs a central `u` with `u² = 1`.
#check CatLib.Tannaka.IsSuperFiberFunctor
#check CatLib.Tannaka.IsSuperFiberFunctor.reconstruct
#check CatLib.isSuperTannakian_iff_exists_fdRep

#check CatLib.FiniteGroupRepresentations.functionAlgebra
#check CatLib.FiniteGroupRepresentations.functionAlgebra_galois

/-! ## De-equivariantization -/

-- The central commutative algebra `Ind(𝟙)` has pointwise multiplication.
-- Its right modules recover `C` as a module category over `Cᴳ`.
#check CatLib.EquivariantObject.centralFunctionAlgebra
#check CatLib.EquivariantObject.regularModules
#check CatLib.EquivariantObject.recovery
#check CatLib.CentralMonObj.monoidal
#check CatLib.CentralMonObj.freeMonoidal
#check CatLib.EquivariantObject.recoveryMonoidal

-- Right translations act on modules over the image of `k^G`.
-- Galois descent gives the comparison `C ≌ (C_G)ᴳ`.
#check CatLib.Deequivariantization.action
#check CatLib.GaloisAlgebra.descent
#check CatLib.Deequivariantization.centralRecovery
#check CatLib.Deequivariantization.centralRecoveryMonoidal

/-! ## Crossed braidings -/

-- On a homogeneous `X` of degree `g`, the crossing has target `T g Y ⊗ X`.
#check CatLib.CrossedBraiding
-- A trivial action allows exactly gradings with central support. In the
-- other direction any braided action works for a grading concentrated at 1.
#check CatLib.CrossedBraiding.ofCentralSupport
#check CatLib.CrossedBraiding.nonempty_trivial_iff
#check CatLib.CrossedBraiding.trivialAction
#check CatLib.CrossedBraiding.trivialGrading
#check CatLib.CrossedBraiding.gaugedIso_trivialGrading
#check CatLib.CrossedBraiding.neutralBraidedFusion
#check CatLib.CrossedBraiding.gauging
#check CatLib.CrossedBraiding.gaugedFusion
#check CatLib.CrossedBraiding.gauged_mugerCenter_sup_iff
-- `Cᴳ` is nondegenerate iff the grading is faithful and `C₁` is nondegenerate.
#check CatLib.CrossedBraiding.gauging_nondegenerate_iff
