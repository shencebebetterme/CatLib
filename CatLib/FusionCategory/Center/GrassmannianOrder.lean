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
variable {G : Type} [Group G] [Fintype G]
namespace TwistedGradedVec
open BraidedAutEquivClass
open SubgroupDatum ScalarCocycle
local notation "V" => Untwisted ℂ G
local notation "Z" => Center (Untwisted ℂ G)
local notation "A" => BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))
local notation "Sub" => ClosedSimpleClasses ℂ (Center (Untwisted ℂ G))
local notation "H²" => ScalarH2 G ℂˣ
local notation "Δ" => inductionClass (G := G)
local notation "π₂" => classes G ℂˣ
local notation "S₀" => Subtype.val (canonicalCopy G)
local notation "Stab" => MulAction.stabilizer (BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))) (Subtype.val (canonicalCopy G))

abbrev StabilizerParameters (G : Type) [Group G] :=
  SemidirectProduct (ScalarH2 G ℂˣ) (OuterAut G) (outerAction G ℂˣ)

def parameterAction (G : Type) [Group G] [Fintype G] :
    StabilizerParameters G →* BraidedAutEquivClass ℂ (Center (Untwisted ℂ G)) :=
  SemidirectProduct.lift (secondInduction G) (outerInduction G) induction_conj

theorem parameterAction_apply (p : MulAut G) (j : scalarCocycles G ℂˣ) :
    parameterAction G ⟨π₂ j,outer G p⟩ = inductionClass p⁻¹ j :=
  induction_product p j

theorem parameterAction_injective : Function.Injective (parameterAction G) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨c,o⟩ h
  obtain ⟨p,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := G)).range) o
  obtain ⟨j,rfl⟩ := classes_surjective c
  change parameterAction G ⟨π₂ j,outer G p⟩ = 1 at h
  rw [parameterAction_apply,inductionClass_eq_one_iff,← outer_eq_one,map_inv,inv_eq_one] at h
  change (⟨π₂ j,outer G p⟩ : StabilizerParameters G) = 1
  rw [h.1,h.2]
  rfl

theorem range_parameterAction : (parameterAction G).range = (Stab) := by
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
    StabilizerParameters G ≃* MulAction.stabilizer
      (BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))) (canonicalCopy G).val :=
  (MonoidHom.ofInjective parameterAction_injective).trans
    (MulEquiv.subgroupCongr range_parameterAction)

theorem stabilizerEquiv_apply (p : MulAut G) (j : scalarCocycles G ℂˣ) :
    (stabilizerEquiv G ⟨π₂ j,outer G p⟩).val = inductionClass p⁻¹ j :=
  parameterAction_apply p j

/-- Corollary 7.7 in the center formulation. -/
theorem centerAut_order (G : Type) [Group G] [Fintype G] :
    Nat.card (BraidedAutEquivClass ℂ (Center (Untwisted ℂ G))) =
      Nat.card (ScalarH2 G ℂˣ) * Nat.card (OuterAut G) * Nat.card (representationOrbit G) := by
  rw [(canonicalCopy G).property.order,
    ← Nat.card_congr (stabilizerEquiv G).toEquiv,
    Nat.card_congr (SemidirectProduct.equivProd (φ := outerAction G ℂˣ)),
    Nat.card_prod,mul_comm]
  rfl

/-- Corollary 7.8. If the group has no nontrivial normal abelian subgroup,
the stabilizer description computes the entire group. -/
def centerAutEquiv (noab : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H = ⊥) :
    (A) ≃* StabilizerParameters G :=
  ((stabilizerEquiv G).trans ((MulEquiv.subgroupCongr (stabilizer_eq_top noab)).trans
    Subgroup.topEquiv)).symm

end TwistedGradedVec
end CatLib
