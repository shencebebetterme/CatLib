/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:57:43 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NeutralGenerator
public import CatLib.FusionCategory.Dimension.RepresentationComparison

/-! # Gelaki–Naidu, Theorem 4.1. The neutral component is Rep(H) -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra MonObj
open DoubleCosetSupport MonoidalLeftAction
open scoped Classical MonoidalLeftAction FiniteGroupRepresentations
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H
local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "R" => Bimodule.right (Bimod.regular (algebra H (Set.toFinite _) ψ hψ hω))
local notation "j" => basisInclusion (k := k) H (Set.toFinite _)

variable [IsAlgClosed k] [CharZero k]
local notation "N" => neutralClasses (hω := hω) (hψ := hψ)
local notation "S" => regularStabilizer (hω := hω) (hψ := hψ)

local notation "U" => neutralFunctor (hω := hω) (hψ := hψ)
local notation "Y" => neutralGenerator (hω := hω) (hψ := hψ)
variable [Fintype (SimpleClass (GroupTheoreticalCategory hω H ψ hψ))]

local instance subgroupOrder : NeZero (Nat.card H : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

/-- The neutral component has global Frobenius–Perron dimension |H|. -/
theorem neutral_dimension : fusionGlobalFPDim (C := (N).Category) k = Nat.card H := by
  exact (FiniteGroupRepresentations.dimension_of_representing k (C := (N).Category) (H := H) (U) Y
    (fun P => (generatorHom P).finrank_eq)).trans (congrArg Nat.cast (generatorEnd (hω := hω) (hψ := hψ)))

/-- The tensor comparison hits every finite-dimensional representation of H. -/
instance neutral_isEquivalence : (U).IsEquivalence := by
  exact FiniteGroupRepresentations.equivalence_of_representing k (C := (N).Category) (H := H) (U) Y
    (fun P => (generatorHom P).finrank_eq) (generatorEnd (hω := hω) (hψ := hψ))

/-- Evaluation on the regular right module realizes the neutral tensor equivalence. -/
theorem neutral_equivalence :
    ∃ e : (N).Category ≌ FDRep k H, Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  let e := @Functor.asEquivalence _ _ _ _ (U) neutral_isEquivalence
  exact ⟨e,⟨neutral_monoidal⟩,neutral_linear⟩

end CatLib.GroupTheoreticalCategory
