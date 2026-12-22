/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:26:47 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Exhaustion
public import CatLib.FusionCategory.FusionMultiplicity.ClosedCrossing

/-! # The closed crossings of the three families -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open Label CategoryTheory MonoidalCategory Bicharacter Lens FusionCenter FusionMultiplicity.Rules
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
local notation "C" => Category χ τ
local notation "L" => line χ τ

def term (l : Labels χ) (a : Label A) :=
  (if a = duality then τ else 1)⁻¹ * (crossing χ τ l).R a (dual a) (grp 0)

theorem fixed (l : Labels χ) (a : Label A) :
    (crossing χ τ l).σ (dual a) a = a := by
  rcases l with ⟨x,b⟩|p|⟨q,b⟩ <;> cases a <;> rfl

theorem summand (l : Labels χ) (a : Label A) (ha : a ∈ (crossing χ τ l).support) :
    let P := crossing χ τ l
    let Z := obj χ τ l
    η_ Z.1 (Z.1ᘁ) ≫ (show Z.1 ⟶ Z.1 from P.proj a ≫ P.inc a) ▷ (Z.1ᘁ : C) ≫
      (Z.2.β _).hom ≫ ε_ Z.1 (Z.1ᘁ) = term χ τ l a • 𝟙 (𝟙_ C) := by
  let P := crossing χ τ l
  let Z := obj χ τ l
  refine (closure_summand Z.2 (linePairing χ τ a) (P.proj a) (P.inc a)).trans ?_
  let s := ((recoupling χ τ).F a (dual a) a a (rules A).vacuum (rules A).vacuum)⁻¹
  have h := P.slice a (dual a) s ha (fixed χ τ l a)
    (by rw [vacuum_unique]; simp)
  dsimp only [s] at h
  have hs : s = (if a = duality then τ else 1)⁻¹ := by unfold s; rw [vacuum_forward]
  change _ = (s * P.R a (dual a) (grp 0)) • 𝟙 (𝟙_ C) at h
  unfold term
  rw [← hs]
  exact h

theorem closed_sum (l : Labels χ) :
    let Z := obj χ τ l
    crossingClosure Z (Zᘁ) =
      (∑ a ∈ (crossing χ τ l).support.toFinset, term χ τ l a) • 𝟙 (𝟙_ (Center (C))) := by
  let P := crossing χ τ l
  let Z := obj χ τ l
  apply Center.ext
  change η_ Z.1 (Z.1ᘁ) ≫ (Z.2.β _).hom ≫ ε_ Z.1 (Z.1ᘁ) =
    (∑ a ∈ P.support.toFinset, term χ τ l a) • 𝟙 (𝟙_ C)
  rw [Finset.sum_smul]
  have total : ∑ a ∈ P.support.toFinset, (show Z.1 ⟶ Z.1 from P.proj a ≫ P.inc a) = 𝟙 Z.1 :=
    P.resolution
  calc
    _ = η_ Z.1 (Z.1ᘁ) ≫ (∑ a ∈ P.support.toFinset, (show Z.1 ⟶ Z.1 from P.proj a ≫ P.inc a)) ▷
        (Z.1ᘁ : C) ≫ (Z.2.β _).hom ≫ ε_ Z.1 (Z.1ᘁ) := by rw [total,id_whiskerRight,Category.id_comp]
    _ = _ := by
      rw [sum_whiskerRight,Preadditive.sum_comp,Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun a ha => summand χ τ l a (Set.mem_toFinset.mp ha)

end CatLib.TambaraYamagami.Double
