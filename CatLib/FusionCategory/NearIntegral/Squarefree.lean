/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:48:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Lifts
public import CatLib.FusionCategory.NearIntegral.PointedCommutativity

/-! # Commutativity in arbitrary rank from squarefree arithmetic -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)

open Spectrum
include h

theorem central_lifts_of_dvd [Fintype (SimpleClass (Center C))]
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (dv : N ∣ ∑ i : L, Column.weight ρ i)
    (i : I) (hi : i ≠ ρ) : ∃ Z : Center C, Nonempty (i.rep ≅ Z.1) := by
  obtain ⟨T,t,sub,eq,lift⟩ := ordinary_support h irr
  rw [eq] at dv
  have pos (j : I) (hj : j ≠ ρ) : 0 < n j ^ 2 := by
    apply sq_pos_of_pos
    have q := fusionFPDim_rep_pos ℂ j
    rw [h.fusion_natural hj] at q
    dsimp only
    exact_mod_cast q
  have lo := Int.le_of_dvd (sum_pos (fun j hj => pos j (mem_erase.mp (sub hj)).1) t) dv
  apply lift
  by_contra miss
  exact (sum_lt_sum_of_subset sub (i:=i) (mem_erase.mpr ⟨hi,mem_univ _⟩)
    miss (pos i hi) (fun _ _ _ => sq_nonneg _)).not_ge lo

theorem commutative_of_central_lifts
    (lift : ∀ i : I, i ≠ ρ → ∃ Z : Center C, Nonempty (i.rep ≅ Z.1)) :
    IsMulCommutative (GrothendieckRing C) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  have e (i : I) : LinearMap.mulLeft ℤ (of i.rep) = LinearMap.mulRight ℤ (of i.rep) := by
    apply (simpleBasis ℂ).ext
    intro j
    rw [simpleBasis_apply]
    by_cases eq : i = ρ
    · rw [eq]; exact h.exceptional_commutes j
    obtain ⟨Z,⟨e⟩⟩ := lift i eq
    change of i.rep * of j.rep = of j.rep * of i.rep
    rw [of_iso e,← of_tensor,← of_tensor]
    exact of_iso (Z.2.β j.rep)
  have f : LinearMap.mulLeft ℤ b = LinearMap.mulRight ℤ b := by
    apply (simpleBasis ℂ).ext
    intro i
    rw [simpleBasis_apply]
    exact (LinearMap.congr_fun (e i) b).symm
  exact (LinearMap.congr_fun f a).symm

theorem central_lifts_of_squarefree (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (co : IsCoprime N m)
    (i : I) (hi : i ≠ ρ) : ∃ Z : Center C, Nonempty (i.rep ≅ Z.1) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  obtain ⟨f,e⟩ := W.mass h sf
  refine h.central_lifts_of_dvd irr ?_ i hi
  exact co.pow_right.dvd_of_dvd_mul_left
    (show N ∣ m^2 * ∑ j : L, Column.weight ρ j from ⟨f,e.symm⟩)

/-- Proposition 4.4 in any rank when κ = mN, m is coprime to N and
the discriminant factor m²N+4 is squarefree. -/
theorem commutative_of_squarefree (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (co : IsCoprime N m) :
    IsMulCommutative (GrothendieckRing C) := by
  exact h.commutative_of_central_lifts (h.central_lifts_of_squarefree irr km sf co)

end CatLib.IsNearIntegralAt
