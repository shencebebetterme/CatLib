module

public import CatLib.Models.GradedVec.Twist.EtaleCover
public import CatLib.Models.GradedVec.Twist.EtaleCondensation
public import CatLib.FusionCategory.ExtensionAction

/-! # A Lagrangian algebra in the local category

For A = A(H,F,γ,ε), restriction of scalars on A(F,F,γ) gives a local
algebra L of dimension |H/F|. The |H/F| translations survive as independent
algebra endomorphisms in the local category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory TwistedGradedVec FusionCenter LocalModules
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "𝒜" => Mon.X (P.algebra h n)
local notation "Q" => P.H ⧸ P.F.subgroupOf P.H

/-- The full-support extension regarded as a commutative algebra over A. -/
abbrev localCover : CommMon (LocalModules (𝒜)) := fromExtension (P.inclusion h n).hom

local notation "L" => P.localCover h n

/-- Restriction divides FP dimensions by FPdim(A), giving FPdim(L) = |H/F|. -/
theorem localCover_fpDim :
    letI := braidedFusion ℂ (𝒜) (P.connectedEtale h n)
    letI := (braidedFusion ℂ (𝒜) (P.connectedEtale h n)).rigid
    fusionFPDim ℂ (L).X = Nat.card (Q) := by
  let := braidedFusion ℂ (𝒜) (P.connectedEtale h n)
  let := (braidedFusion ℂ (𝒜) (P.connectedEtale h n)).rigid
  apply mul_left_cancel₀ (show fusionFPDim ℂ (𝒜) ≠ 0 from ?_)
  · rw [← fpDim_carrier ℂ (𝒜) (P.connectedEtale h n)]
    change fusionFPDim ℂ (P.cover.centerObject h n) =
      fusionFPDim ℂ (P.centerObject h n) * _
    rw [P.cover.fpDim,P.fpDim,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
      P.dimension_mul_quotient]
    exact congrArg Nat.cast (P.F.index_mul_card.trans Nat.card_eq_fintype_card)
  · change fusionFPDim ℂ (P.centerObject h n) ≠ 0
    rw [P.fpDim]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr P.H.index_ne_zero_of_finite)
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- L is Lagrangian in Z(Vec_G^ω)_A⁰. -/
theorem localCover_lagrangian :
    letI := braidedFusion ℂ (𝒜) (P.connectedEtale h n)
    letI := (braidedFusion ℂ (𝒜) (P.connectedEtale h n)).rigid
    IsLagrangianAlgebra ℂ (L).X := by
  let := braidedFusion ℂ (𝒜) (P.connectedEtale h n)
  let := (braidedFusion ℂ (𝒜) (P.connectedEtale h n)).rigid
  refine ⟨fromExtension_connectedEtale ℂ (𝒜) (P.inclusion h n).hom
    (P.cover.connectedEtale h n),?_⟩
  rw [P.localCover_fpDim,P.local_globalFPDim]

/-- The quotient group acts by linearly independent algebra endomorphisms
in the local category. -/
theorem localCover_action : HasIndependentAction ℂ (L).toMon (Q) :=
  independentAction_of_extension ℂ (P.quotientAction h n) (P.inclusion h n)
    (P.inclusion_quotientAction h n) (P.quotientAction_independent h n)

end CatLib.TwistedEtaleDatum
