/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:52:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisRank
public import CatLib.FusionCategory.Dimension.Morita
public import CatLib.FusionCategory.Dimension.Condensation
public import CatLib.FusionCategory.Pointed.SizedWitness
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery

/-! # Group-theoreticality via pointed de-equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory Limits BraidedCategory
open scoped Classical
open RightModules FiniteGroupRepresentations GaloisAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

local notation "A" => algebra F
local notation "D" => Modules F
local notation "ρ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

/-- The distinct homogeneous lifts of the simple right modules
already account for the full dimension of the Morita dual. -/
theorem groupTheoretical_of_pointed_modules
    (pt : letI := fusion k (A).X (functionAlgebra_connectedEtale F)
          IsPointedTensorCategory (C := D)) :
    IsGroupTheoreticalFusion k C := by
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := rigid k (A).X et.1.2
  let := fusion k (A).X et
  let := SimpleClass.fintype k D
  let := FusionCategory.simpleUnit k (C := D)
  let : Nonempty (SimpleClass D) := ⟨SimpleClass.of (𝟙_ D)⟩
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let t : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let : IsIso (canonicalMap (functionAlgebra k G) (rightTranslation k G)) :=
    functionAlgebra_galois k G
  let : IsIso (canonicalMap A ρ) :=
    isIso_canonicalMap_map F (functionAlgebra k G) (rightTranslation k G)
  have irr := indecomposable k (A).X et
  let B := bimoduleFusion k A et.1.2 irr
  let := B.rigid
  let := B.monoidalPreadditive
  let := SimpleClass.fintype k (Bimod A A)
  let := bimoduleForgetLinear k A et.1.2 irr
  apply groupTheoretical_of_pointedPartner (P := Bimod A A) _
    (HaveEquivalentCenters.ofLinear (bimoduleCenterEquivalence k A et.1.2 irr).symm)
  apply (pointed_iff_globalFPDim_eq_rank k).mpr
  apply le_antisymm _ (rank_le_globalFPDim k)
  have base : fusionFPDim k (A).X = Fintype.card G := by
    change fusionFPDim k (F.obj (functions k G)) = _
    rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm,FiniteGroupRepresentations.fusionFPDim_eq_finrank,
      Module.finrank_eq_nat_card_basis (Pi.basisFun k G),Nat.card_eq_fintype_card]
  have dim := RightModules.globalFPDim k (A).X et
  rw [base,(pointed_iff_globalFPDim_eq_rank k).mp pt,eq_div_iff (by positivity)] at dim
  rw [← (bimoduleMoritaDual k A et.1.2 irr).globalFPDim
    (exactAction_of_separable k (A).X et.1.2),← dim,mul_comm]
  exact_mod_cast rank_lower k A ρ t et.1.2

end CatLib.Deequivariantization
