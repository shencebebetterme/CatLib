/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:52:23 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleGraphs
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.TensorCategory.Module.FiniteModules
public import CatLib.FusionCategory.Symmetric.Separability

/-! # Graphs attached to connected algebras in the SU(2) categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A perfect multiplication pairing and trivial twist turn the nonzero
ribbon dimension into the separability criterion for connected algebras. -/
theorem connectedEtale_of_perfect_pairing (k : Type*) [Field k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (r : RibbonStructure C) (A : C) [MonObj A] [IsCommMonObj A]
    (connected : Module.finrank k (𝟙_ C ⟶ A) = 1) (t : A ⟶ 𝟙_ C)
    (p : ExactPairing A A) (cap : p.evaluation' = μ[A] ≫ t)
    (ht : r.θ.hom.app A = 𝟙 A) (hn : (r.toPivotal.dim A).asHom ≠ 0) :
    IsConnectedEtaleAlgebraObject k A := by
  let := FrobeniusPairing.isIso_toDual_of_pairing t p cap
  refine ⟨⟨inferInstance,FrobeniusPairing.separable_of_connected_pairing k A connected t ?_⟩,connected⟩
  change (leftQuantumTrace (r.θ.hom.app A ≫ (drinfeldIso A).hom)).asHom ≠ 0 at hn
  erw [ht,Category.id_comp] at hn
  exact hn

namespace SlTwo.SU2
variable {k : ℕ}

/-- The algebra need only be connected and separable for the ADE bound. -/
theorem ade_rightModules (hk : 1 ≤ k) (A : SU2 k) [MonObj A]
    (sep : IsSeparableAlgebraObject A) (dim : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A) = 1) :
    IsADEModuleGraph (RightModules A) (line k ⟨1,by omega⟩) (k+2) := by
  let : LinearModuleCategory (SU2 k) (RightModules A) ℂ := RightModules.linearModuleCategory ℂ A
  let := RightModules.finiteAbelian_of_separable ℂ A sep
  let := RightModules.simple_regular_of_finrank_one ℂ A
    (RightModules.semisimple_of_fusion ℂ sep _) dim
  let : Nonempty (SimpleClass (RightModules A)) := ⟨SimpleClass.of (RightModules.regular A)⟩
  exact ade_moduleGraph hk _ (RightModules.semisimple_of_fusion ℂ sep)
    (RightModules.indecomposable_of_separable_of_finrank_one ℂ A sep dim)

end SlTwo.SU2
end CatLib
