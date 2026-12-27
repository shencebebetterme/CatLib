/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1607 and R1608.
-/
module

public import CatLib.TwoCategory.Gray.LoopCondensation
public import CatLib.FusionCategory.Symmetric.MaximalCondensation

/-! # Residual point particles after maximal condensation

The algebra of a maximal condensation is full-dimensional in the bosonic
case and half-dimensional in the fermionic case. Its local modules are
braided equivalent to vector spaces or super vector spaces, respectively.
This identifies the residual category of particles, without assuming a
realization as the entire boundary of a topological order.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.BraidedFusion

open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type*} [Bicategory B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B} (C : BraidedFusion k G)

local notation "Ω" => EndMonoidal G.unit

/-- The two possible residual categories are distinguished by the original
point particles, independently of the choice of maximal algebra. -/
theorem residual_dichotomy :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := G.braided
    letI := C.fusion.braidedLoops
    ∀ (A : Ω) [MonObj A] (et : IsConnectedEtaleAlgebraObject k A),
      IsMax (CondensableAlgebraClass.of et) →
      letI := et.1.1
      letI := LocalModules.braidedFusion k A et
      (¬ C.HasEmergentFermions → fusionGlobalFPDim (C := Ω) k = fusionFPDim k A ∧
        Nonempty (LinearBraidedEquivalence k (LocalModules A) (FGModuleCat.{w} k))) ∧
      (C.HasEmergentFermions → fusionGlobalFPDim (C := Ω) k = 2 * fusionFPDim k A ∧
        Nonempty (LinearBraidedEquivalence k (LocalModules A) (SVec k))) := by
  let := C.fusion.finite
  let := endRigid G.unit
  let := C.fusion.braidedLoops
  let := C.braid.symmetricLoopsOfBraiding
  intro A m et maximal
  let := et.1.1
  let := LocalModules.braidedFusion k A et
  let := (LocalModules.braidedFusion k A et).rigid
  have an := (LocalModules.anisotropic_iff_maximal k A et).mpr maximal
  have size := LocalModules.maximal_dimension A et maximal
  constructor
  · intro no
    have tan : IsTannakian k Ω := by
      by_contra nt
      exact no ⟨isSuperTannakian_of_symmetric_over k Ω, nt⟩
    have one := an.dim_one_of_tannakian ((LocalModules.tannakian_iff A et).mpr tan)
    let := FusionCategory.simpleUnit (C := LocalModules A) k
    exact ⟨size.1 tan, ⟨UnitHom.equivalenceSmall k
      ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp one)⟩⟩
  · intro fermions
    have nt := mt (LocalModules.tannakian_iff A et).mp fermions.2
    exact ⟨size.2 fermions.2,
      (tannakian_or_sVec_of_two k (an.dim_two_of_not_tannakian nt)).resolve_left nt⟩

end CatLib.TwoCategory.Gray.BraidedFusion
