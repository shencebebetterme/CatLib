/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:23:00 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionClasses
public import CatLib.FusionCategory.Center.RepresentationStabilizer

/-! # Induction onto the stabilizer of Rep(G) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
  TwistedGradedVec.braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G]
namespace TwistedGradedVec
open BraidedAutEquivClass
open SubgroupDatum
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
local notation "A" => BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))
local notation "Sub" => ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))

/-- Nikshych–Riepel, Lemma 6.10. -/
theorem mem_stabilizer_iff_induced (a : A) :
    a ∈ MulAction.stabilizer (A) (canonicalCopy (𝕜 := 𝕜) G).val ↔
    ∃ (P : V ⥤ V) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear 𝕜),
      a = induce 𝕜 P := by
  refine Quotient.inductionOn a fun E => ?_
  change of E ∈ _ ↔ _
  rw [mem_stabilizer_iff,induction_image]
  constructor
  · rintro ⟨P,m,e,d,l,w⟩
    exact ⟨P,m,e,d,l,of_eq_iff.mpr w⟩
  · rintro ⟨P,m,e,d,l,w⟩
    exact ⟨P,m,e,d,l,of_eq_iff.mp w⟩

end TwistedGradedVec
end CatLib
