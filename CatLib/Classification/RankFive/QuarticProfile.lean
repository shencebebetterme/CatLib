/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:57 +08:00
-/
module

public import CatLib.Classification.RankFive.StrictRatio
public import CatLib.Classification.RankFive.PerronOrbit
public import CatLib.Classification.RankFive.SignedSeparation
public import CatLib.FusionCategory.Sphericalization.DimensionFieldLift

/-! # The two orbits of the signed character table in quartic degree

The orbit of the signed dimension character is indexed by the actual
automorphisms of the dimension field. A single fixed row remains. Its
ordinary and signed masses are the reciprocals of the two rational
codegrees, so the former codegree divides the latter.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "e" => signedDimensionCharacter C

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "J" => characterPerm R
local notation "Y" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
variable {γ : G}

namespace SignedDeficit
variable (p : SignedDeficit C γ)
include p

theorem signed_complement (deg : Module.finrank ℚ (dimensionField C) = 4) :
    ∃ ψ : K, (∀ χ : K, χ ∈ p.profile.orbitᶜ ↔ χ = ψ) ∧
      (∀ τ : G, τ.toRingHom.comp ψ = ψ) := by
  have card : (p.profile.orbitᶜ).card = 1 := by
    rw [Finset.card_compl,p.profile.card_orbit,p.full,p.rank]
    exact congrArg (5 - ·) deg
  obtain ⟨ψ,hψ⟩ := Finset.card_eq_one.mp card
  have out (χ : K) : χ ∈ p.profile.orbitᶜ ↔ χ = ψ := by rw [hψ,Finset.mem_singleton]
  exact ⟨ψ,out,fun τ => (out _).mp ((p.profile.complement_stable τ ψ).mp
    ((out ψ).mpr rfl))⟩

theorem orbit_x (g : Γ) :
    (p.profile.x (J (σ g) (e)) : ℂ) = (σ g Y)⁻¹ := by
  change (inductionMass C (J (σ g) (e)) : ℂ) = _
  rw [← inductionMass_action,inductionMass_unit,Complex.ofReal_inv,map_inv₀]

theorem signed_lift_injective :
    Function.Injective (fun g : Γ => J (σ g) (e)) := by
  intro g h eq
  apply perron_codegree_injective p.rank p.irrational (σ) (dimensionFieldLift_apply C)
  exact inv_injective (by rw [← p.orbit_x,← p.orbit_x,show J (σ g) (e) = J (σ h) (e) from eq])

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
    (deg : Module.finrank ℚ (dimensionField C) = 4)
include deg

theorem split_sum {T : Type*} [AddCommMonoid T] {ψ : K} (out : ψ ∈ p.profile.orbitᶜ)
    (w : K → T) :
    ∑ χ : K, w χ = (∑ g : Γ, w (J (σ g) (e))) + w ψ := by
  let ξ : Option Γ → K
    | none => ψ
    | some g => J (σ g) (e)
  have ne (g : Γ) : J (σ g) (e) ≠ ψ := by
    intro eq
    exact (Finset.mem_compl.mp out) (p.profile.in_orbit.mpr ⟨σ g,eq⟩)
  have inj : Function.Injective ξ := by
    rintro (_ | g) (_ | h) eq
    · rfl
    · exact ((ne h) eq.symm).elim
    · exact ((ne g) eq).elim
    · exact congrArg some (p.signed_lift_injective eq)
  have card : Fintype.card (Option Γ) = Fintype.card K := by
    rw [Fintype.card_option,dimensionField_card C,deg,p.full,p.rank]
  let v := Equiv.ofBijective ξ ((Fintype.bijective_iff_injective_and_card ξ).mpr ⟨inj,card⟩)
  rw [← v.sum_comp,Fintype.sum_option,add_comm]
  rfl

theorem complement_x {ψ : K} (out : ψ ∈ p.profile.orbitᶜ)
    (ρ : GrothendieckRing C →+* ℂ) (fix : ∀ τ : G, τ.toRingHom.comp ρ = ρ) :
    (p.profile.x ψ : ℂ) = (dualCodegree ρ)⁻¹ := by
  have sum := congrArg Complex.ofReal p.profile.xsum
  rw [Complex.ofReal_sum,p.split_sum deg out,Complex.ofReal_one] at sum
  simp only [p.orbit_x,quartic_mass p.rank p.irrational deg (σ)
    (dimensionFieldLift_apply C) ρ fix] at sum
  linear_combination sum

end SignedDeficit
end CatLib.RankFive
