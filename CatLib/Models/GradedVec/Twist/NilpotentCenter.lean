/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:30:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NilpotentCentralizer
public import CatLib.Models.FiniteGroupRepresentations.Nilpotence
public import CatLib.FusionCategory.Witt.PointedCenter
public import CatLib.Models.GradedVec.Twist.Solvable

/-! # Nilpotence of twisted doubles detects group nilpotence -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
  {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
local notation "V" => TwistedGradedVec ω h

/-- The canonical Rep(G) is self-centralizing. Hence nilpotence of the
center of Vec_G^ω is independent of the twist. -/
theorem nilpotent_center_iff :
    IsNilpotentFusion (Center (V)) ↔ Group.IsNilpotent G := by
  let : BraidedFusionCategory k (Center (V)) := BraidedFusionCategory.ofExisting k _
  let := SimpleClass.fintype k (V)
  let γ := lineGrading h
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let F := γ.representationFunctor
  let ff := γ.representationFullyFaithful (degreeClasses h).symm.surjective
  let := SimpleClass.fintype k (Center (V))
  let := SimpleClass.fintype k (FDRep k G)
  rw [← FiniteGroupRepresentations.nilpotent_iff k G]
  refine ⟨IsNilpotentFusion.of_embedding k F ff,nilpotent_of_selfCentralizing k F ff ?_⟩
  apply FusionImage.essImage_eq_centralizer_of_dim_sq k F ff (isMugerNondegenerate_center k)
  rw [globalFPDim_center k,globalFPDim h,FiniteGroupRepresentations.globalFPDim k G,
    Nat.card_eq_fintype_card]

end CatLib.TwistedGradedVec
