/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:03:09 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Symmetric.ProperCondensation
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Dimension.DimensionOne
public import CatLib.FusionCategory.Dimension.FiniteSum
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.TensorCategory.Tannaka.Reconstruction
public import CatLib.Models.FiniteGroupRepresentations.Dimension

/-! # One algebra trivializing a Tannakian fusion category

For Rep(G) the regular function algebra trivializes all representations.
Its image under Tannakian reconstruction gives a single connected étale
algebra in the original category. This proves the assertion of EGNO
9.10.11 whenever a symmetric fiber functor is available.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FiniteGroupRepresentations FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [SymmetricCategory C]

/-- Every free module is a sum of copies of the regular module, with free
rank equal to the symmetric dimension of the original object. -/
def TrivializesByFreeModules (A : C) [MonObj A] (et : IsConnectedEtaleAlgebraObject k A) : Prop :=
  letI := et.1.1
  letI := RightModules.fusion k A et
  ∀ X : C, ∃ n : ℕ, symmetricDimension k X = n ∧
    Nonempty ((rightModuleMonad A).free.obj X ≅ ⨁ fun _ : Fin n => 𝟙_ (RightModules A))

/-- The image of the algebra of functions on the Tannaka group suffices
for every object simultaneously, over any algebraically closed field of characteristic zero. -/
theorem IsTannakian.exists_trivializingAlgebra (tan : IsTannakian k C) :
    ∃ (A : C) (_ : MonObj A) (et : IsConnectedEtaleAlgebraObject k A), TrivializesByFreeModules k A et := by
  obtain ⟨G, group, finite, ⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k C).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  let F := E.symm.equiv.functor
  let A := (Deequivariantization.algebra F).X
  have et := Deequivariantization.functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.rigid k A et.1.2
  let := RightModules.fusion k A et
  have dimA : fusionFPDim k A = Nat.card G := by
    let b : Module.Basis G k (functions k G) := Pi.basisFun k G
    change fusionFPDim k (F.obj (functions k G)) = _
    rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b]
  have dim : fusionGlobalFPDim (C := RightModules A) k = 1 := by
    rw [RightModules.globalFPDim k A et, fusionGlobalFPDim_equivalence k E.equiv,
      FiniteGroupRepresentations.globalFPDim k G, dimA, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  refine ⟨A, inferInstance, et, fun X => ?_⟩
  let B := (rightModuleMonad A).free
  obtain ⟨n, ⟨e⟩⟩ := (fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp dim (B.obj X)
  obtain ⟨fiber, br, hf⟩ := tan
  let := hf.preservesFiniteLimits
  let : fiber.Additive := Functor.additive_of_preserves_binary_products _
  have multiplicity : fusionFPDim k X = n := by
    rw [← fusionFPDim_map k B (fun U V => (Functor.Monoidal.μIso B U V).symm)
      (Functor.Monoidal.εIso B).symm, fusionFPDim_iso k e, fusionFPDim_biproduct]
    simp
  rw [fusionFPDim_eq_finrank_of_tensorFunctor fiber hf.finite] at multiplicity
  have rank : Module.finrank k (fiber.obj X) = n := by exact_mod_cast multiplicity
  exact ⟨n, (hf.symmetricDimension_eq_finrank X).trans (congrArg Nat.cast rank), ⟨e⟩⟩

/-- The positivity form of EGNO 9.10.11 over the complex numbers. -/
theorem IsPositiveSymmetric.exists_trivializingAlgebra {D : Type*} [Category* D]
    [FusionCategory ℂ D] [SymmetricCategory D] (pos : IsPositiveSymmetric D) :
    ∃ (A : D) (_ : MonObj A) (et : IsConnectedEtaleAlgebraObject ℂ A),
      TrivializesByFreeModules ℂ A et :=
  pos.isTannakian.exists_trivializingAlgebra ℂ

end CatLib
