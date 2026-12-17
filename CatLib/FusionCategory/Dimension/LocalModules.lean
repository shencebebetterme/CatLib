/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:11:16 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleFusion
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.TensorCategory.Condensation.SeparableExtension

/-! # Dimensions and connectedness of local modules

The inclusion into all modules preserves the FP dimension of each local
object. The free-forgetful adjunction also compares maps out of the local
tensor unit to maps out of the ambient unit, which detects connectedness.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A]

section Connected
variable [IsCommMonObj A]

/-- Evaluation on the unit gives `Hom_{C_A⁰}(A,M) ≃ₗ[k] Hom_C(𝟙,M)`. -/
def unitHomLinearEquiv (M : LocalModules A) :
    (𝟙_ (LocalModules A) ⟶ M) ≃ₗ[k] (𝟙_ C ⟶ M.obj.A) := by
  let F := (IsLocalModule A).ι
  let e := LinearEquiv.ofBijective (F.mapLinearMap k (X := 𝟙_ _) (Y := M))
    ⟨F.map_injective,F.map_surjective⟩
  exact e.trans ((Linear.homCongr k (RightModules.freeUnitIso k A).symm (Iso.refl M.obj)).trans
    (FusionCenter.adjointHomLinearEquiv k (rightModuleMonad A).adj _ _).symm)

/-- The extension equivalence preserves and reflects connectedness,
`dimₖ Hom(A,B) = dimₖ Hom(𝟙,UB)`. -/
theorem extension_connected_iff (B : CommMon (LocalModules A)) :
    Module.finrank k (𝟙_ (LocalModules A) ⟶ B.X) = 1 ↔
      Module.finrank k (𝟙_ C ⟶ ((ambientAlgebra A).obj B).X) = 1 := by
  rw [(unitHomLinearEquiv k A B.X).finrank_eq]
  rfl
end Connected

/-- A connected étale extension `A → B` induces a connected étale algebra in
`C_A⁰`. Connectedness follows from the unit Hom equivalence, and the section
of the relative multiplication is induced by the ambient separability section. -/
theorem fromExtension_connectedEtale [IsCommMonObj A] {B : C} [MonObj B] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u] (hB : IsConnectedEtaleAlgebraObject k B) :
    IsConnectedEtaleAlgebraObject k (fromExtension u).X := by
  refine ⟨⟨(fromExtension u).comm, fromExtension_separable u hB.1.2⟩, ?_⟩
  exact ((unitHomLinearEquiv k A (ofExtension u)).finrank_eq).trans hB.2

variable [IsAlgClosed k] (h : IsConnectedEtaleAlgebraObject k A)

/-- Each local object has the same intrinsic FP dimension in `C_A⁰` and `C_A`. -/
theorem fpDim_inclusion (M : LocalModules A) :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    letI := RightModules.fusion k A h
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    fusionFPDim k M.obj = fusionFPDim k M := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let F := (IsLocalModule A).ι
  exact fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm M

/-- For a local module, `FPdim_C(M) = FPdim_C(A) FPdim_{C_A⁰}(M)`. -/
theorem fpDim_carrier (M : LocalModules A) :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    fusionFPDim k M.obj.A = fusionFPDim k A * fusionFPDim k M := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  rw [← fpDim_inclusion k A h, RightModules.fpDim_carrier k A h]

end CatLib.LocalModules
