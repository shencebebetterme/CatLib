/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:58:57 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CharacterKernel
public import CatLib.GroupTheory.ExtensionAction

/-! # Crossed product description of the invertible classes

A section of the realized normalizer subgroup gives the multiplication
factor by tensoring the chosen lifts. No particular section is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open ExtensionH2
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

variable [IsAlgClosed k] [CharZero k]
local notation "S" => invertibleExtension (hω := hω) (hψ := hψ)

/-- Gelaki–Naidu, Theorem 5.2 in intrinsic coordinates. -/
def invertibleCrossedEquiv (σ : (S).Section) :
    Crossed (factor_cocycle (hasQuotientAction (S)) σ) ≃* (Skeleton D)ˣ :=
  (crossedEquiv (S) σ).toMulEquiv

theorem invertibleCrossedEquiv_apply (σ : (S).Section)
    (z : Crossed (factor_cocycle (hasQuotientAction (S)) σ)) :
    invertibleCrossedEquiv σ z = characterHom z.left * σ z.right := rfl

end CatLib.GroupTheoreticalCategory
