/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:37:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.StabilizerParameters

/-! # Order of the braided automorphism group of the center of Vec_G -/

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
open SubgroupDatum ScalarCocycle
local notation "V" => Untwisted 𝕜 G
local notation "Z" => Center (Untwisted 𝕜 G)
local notation "A" => BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))
local notation "Sub" => ClosedSimpleClasses 𝕜 (Center (Untwisted 𝕜 G))
local notation "H²" => ScalarH2 G 𝕜ˣ
local notation "Δ" => inductionClass (G := G)
local notation "π₂" => classes G 𝕜ˣ
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := 𝕜) G)
local notation "Stab" => MulAction.stabilizer (BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))) (Subtype.val (canonicalCopy (𝕜 := 𝕜) G))

abbrev StabilizerParameters (G : Type) [Group G] :=
  SemidirectProduct (ScalarH2 G 𝕜ˣ) (OuterAut G) (outerAction G 𝕜ˣ)

def parameterAction (G : Type) [Group G] [Fintype G] :
    StabilizerParameters (𝕜 := 𝕜) G →* BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G)) :=
  SemidirectProduct.lift (secondInduction (𝕜 := 𝕜) G) (outerInduction (𝕜 := 𝕜) G) induction_conj

omit [CharZero 𝕜] in
theorem parameterAction_apply (p : MulAut G) (j : scalarCocycles G 𝕜ˣ) :
    parameterAction (𝕜 := 𝕜) G ⟨π₂ j,outer G p⟩ = inductionClass p⁻¹ j :=
  induction_product p j

omit [CharZero 𝕜] in
theorem parameterAction_injective : Function.Injective (parameterAction (𝕜 := 𝕜) G) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨c,o⟩ h
  obtain ⟨p,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := G)).range) o
  obtain ⟨j,rfl⟩ := classes_surjective c
  change parameterAction (𝕜 := 𝕜) G ⟨π₂ j,outer G p⟩ = 1 at h
  rw [parameterAction_apply,inductionClass_eq_one_iff,← outer_eq_one,map_inv,inv_eq_one] at h
  change (⟨π₂ j,outer G p⟩ : StabilizerParameters (𝕜 := 𝕜) G) = 1
  rw [h.1,h.2]
  rfl

theorem range_parameterAction : (parameterAction (𝕜 := 𝕜) G).range = (Stab) := by
  ext a
  rw [mem_stabilizer_iff_parameters]
  constructor
  · rintro ⟨⟨c,o⟩,rfl⟩
    obtain ⟨p,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := G)).range) o
    obtain ⟨j,rfl⟩ := classes_surjective c
    exact ⟨p⁻¹,j,parameterAction_apply p j⟩
  · rintro ⟨p,j,rfl⟩
    exact ⟨⟨π₂ j,outer G p⁻¹⟩,(parameterAction_apply p⁻¹ j).trans (by rw [inv_inv])⟩

/-- Nikshych–Riepel, Corollary 6.9 and equation (30). -/
def stabilizerEquiv (G : Type) [Group G] [Fintype G] :
    StabilizerParameters (𝕜 := 𝕜) G ≃* MulAction.stabilizer
      (BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))) (canonicalCopy (𝕜 := 𝕜) G).val :=
  (MonoidHom.ofInjective parameterAction_injective).trans
    (MulEquiv.subgroupCongr range_parameterAction)

theorem stabilizerEquiv_apply (p : MulAut G) (j : scalarCocycles G 𝕜ˣ) :
    (stabilizerEquiv (𝕜 := 𝕜) G ⟨π₂ j,outer G p⟩).val = inductionClass p⁻¹ j :=
  parameterAction_apply p j

/-- Corollary 7.7 in the center formulation. -/
theorem centerAut_order (G : Type) [Group G] [Fintype G] :
    Nat.card (BraidedAutEquivClass 𝕜 (Center (Untwisted 𝕜 G))) =
      Nat.card (ScalarH2 G 𝕜ˣ) * Nat.card (OuterAut G) * Nat.card (representationOrbit (𝕜 := 𝕜) G) := by
  rw [(canonicalCopy (𝕜 := 𝕜) G).property.order,
    ← Nat.card_congr (stabilizerEquiv (𝕜 := 𝕜) G).toEquiv,
    Nat.card_congr (SemidirectProduct.equivProd (φ := outerAction G 𝕜ˣ)),
    Nat.card_prod,mul_comm]
  rfl

/-- Corollary 7.8. If the group has no nontrivial normal abelian subgroup,
the stabilizer description computes the entire group. -/
def centerAutEquiv (noab : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H = ⊥) :
    (A) ≃* StabilizerParameters (𝕜 := 𝕜) G :=
  ((stabilizerEquiv (𝕜 := 𝕜) G).trans ((MulEquiv.subgroupCongr (stabilizer_eq_top noab)).trans
    Subgroup.topEquiv)).symm

end TwistedGradedVec
end CatLib
