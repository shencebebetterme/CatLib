/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:40:26 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleRegular
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.FusionCategory.FrobeniusSeparability
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # Condensation by A(H,F,γ,ε)

For the positive spherical normalization the twist of A is trivial, hence
its Drinfeld trace is [G:H]|F|. Simplicity of the regular module gives
separability. The local dimension follows from nondegeneracy of the center.
See Davydov–Simmons, Theorems 2.19 and 2.20.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false

section
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω)

/-- A homogeneous section f of degree a satisfies r_a(f) = f. -/
theorem translate_self {a : G} (f : P.transferFiber a) : P.translate h a (a := a) rfl f = f := by
  apply Subtype.ext
  funext x
  by_cases ha : P.active a x
  · have e := P.blockProduct_comm ha ha
    have fixed : rightConjugation a a = a := by simp [rightConjugation]
    rw [fixed,mul_assoc] at e
    have prod := mul_left_cancel ((mul_one (P.blockProduct a a x)).trans e)
    change (doubleTheta ω a a x : kˣ).val * f.val (a*x) = f.val x
    rw [ConjugationAction.target_eq a x,f.property.2 _ _ (P.le ha),← mul_assoc,
      ← Units.val_mul,← prod,Units.val_one,one_mul]
  · exact ((P.translate h a (a := a) rfl f).property.1 x ha).trans (f.property.1 x ha).symm

variable [Fintype G]

/-- Counting the quotient gives [G:H]|F| · |H/F| = |G|. -/
theorem dimension_mul_quotient :
    P.H.index * Nat.card P.F * Nat.card (P.H ⧸ P.F.subgroupOf P.H) = Fintype.card G := by
  have e := P.F.relIndex_mul_card P.H
  rw [inf_eq_left.mpr P.le] at e
  rw [mul_assoc,mul_comm (Nat.card P.F),← Subgroup.index_eq_card]
  exact (congrArg (P.H.index * ·) e).trans (P.H.index_mul_card.trans Nat.card_eq_fintype_card)

end

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → 𝕜ˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "Z" => P.centerObject h n
local notation "A" => Mon.X (P.algebra h n)
local notation "𝒵" => Center (TwistedGradedVec ω h)
local notation "Q" => P.H ⧸ P.F.subgroupOf P.H

/-- The canonical ribbon twist is the identity on A(H,F,γ,ε). -/
theorem twist_eq_id : (centerRibbon h).θ.hom.app (Z) = 𝟙 (Z) := by
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite 𝕜 G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  exact (twist_on_flux h (Z) a v).trans
    ((P.centerObject_transport h n a rfl v).trans (P.translate_self h v))

/-- The categorical dimension d(A) = [G:H]|F| for the normalized ribbon. -/
theorem ribbonDimension :
    ribbonTrace 𝕜 (centerRibbon h) (Z) (𝟙 (Z)) = (P.H.index : 𝕜) * Nat.card P.F := by
  rw [centerDimension_eq_sum,← Nat.cast_sum,← Nat.cast_mul]
  exact congrArg Nat.cast (P.totalDimension h n)

/-- The multiplication of A splits as a bimodule map. -/
theorem separable : IsSeparableAlgebraObject (A) := by
  let := P.simple_regular h n
  apply FrobeniusPairing.separable_of_drinfeldTrace 𝕜 (P.algebra h n)
  intro eq
  have z : (centerRibbon h).trace (𝟙 (Z)) = 0 := by
    rw [RibbonStructure.trace,TensorCategory.ribbonTrace,P.twist_eq_id,Category.id_comp,Category.id_comp]
    exact End.ext eq
  have dim := P.ribbonDimension h n
  change (TensorCategory.unitEndEquiv (k := 𝕜) (C := 𝒵)).symm
    ((centerRibbon h).trace (𝟙 (Z))) = _ at dim
  rw [z,map_zero] at dim
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr P.H.index_ne_zero_of_finite)
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) dim.symm

/-- Every admissible datum gives a connected étale algebra in the center. -/
theorem connectedEtale : IsConnectedEtaleAlgebraObject 𝕜 (A) :=
  ⟨⟨P.algebra_comm h n,P.separable h n⟩,P.connected h n⟩

/-- The global dimension of the category of local A-modules is |H/F|². -/
theorem local_globalFPDim :
    letI := LocalModules.braidedFusion 𝕜 (A) (P.connectedEtale h n)
    letI := (LocalModules.braidedFusion 𝕜 (A) (P.connectedEtale h n)).rigid
    fusionGlobalFPDim (C := LocalModules (A)) 𝕜 = (Nat.card (Q) : ℝ) ^ 2 := by
  let := LocalModules.braidedFusion 𝕜 (A) (P.connectedEtale h n)
  let := (LocalModules.braidedFusion 𝕜 (A) (P.connectedEtale h n)).rigid
  rw [LocalModules.globalFPDim 𝕜 (A) (P.connectedEtale h n)
    (isMugerNondegenerate_center 𝕜 (C := TwistedGradedVec ω h)),
    globalFPDim_center,TwistedGradedVec.globalFPDim]
  change (Fintype.card G : ℝ) ^ 2 / fusionFPDim 𝕜 (Z) ^ 2 = _
  rw [P.fpDim,← P.dimension_mul_quotient,Nat.cast_mul,Nat.cast_mul,mul_pow,
    mul_comm, mul_div_cancel_right₀]
  exact pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr P.H.index_ne_zero_of_finite)
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- The algebra A(H,F,γ,ε) is Lagrangian precisely when F = H. -/
theorem lagrangian_iff : IsLagrangianAlgebra 𝕜 (A) ↔ P.F = P.H := by
  let := LocalModules.braidedFusion 𝕜 (A) (P.connectedEtale h n)
  let := (LocalModules.braidedFusion 𝕜 (A) (P.connectedEtale h n)).rigid
  rw [isLagrangianAlgebra_iff_local_dimension_one 𝕜 (A) (P.connectedEtale h n)
    (isMugerNondegenerate_center 𝕜 (C := TwistedGradedVec ω h)),P.local_globalFPDim,
    ← Subgroup.index_eq_card]
  change (P.F.relIndex P.H : ℝ) ^ 2 = 1 ↔ _
  have ne : (P.F.relIndex P.H : ℝ) ≠ -1 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
  rw [sq_eq_one_iff,or_iff_left ne,
    Nat.cast_eq_one,Subgroup.relIndex_eq_one]
  exact ⟨fun le => le_antisymm P.le le,fun e => e.ge⟩

end CatLib.TwistedEtaleDatum
