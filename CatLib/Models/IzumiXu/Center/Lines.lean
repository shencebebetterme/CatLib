/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:14:36 +08:00
-/
module

public import CatLib.Models.IzumiXu.Center.Certificate
public import CatLib.Models.IzumiXu.Rotation
public import CatLib.Models.IzumiXu.Galois.Radicand
public import CatLib.FusionCategory.FusionMultiplicity.MonomialCenter

/-! # The three central lines of each Izumi–Xu realization

On the group summands the half-braiding is the bicharacter determined
by the Galois image of ω. Its value on the unique noninvertible simple
equals the self-braiding of the central line.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Double
open CategoryTheory Coeff FusionMultiplicity Galois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

variable (s : Branch) (σ : ℂ ≃+* ℂ)
local notation "D" => coefficients s σ
local notation "Channels" => Path Label (Fin s.mult)

def crossing (g : Fin 3) : (rules s).MonomialCrossing ℂ where
  support i := g.castSucc = i
  σ _ a := a
  mem _ _ h := h
  invol _ _ := rfl
  mul := by intros; rfl
  channel := by
    have h : ∀ a b c u, (rules s).allows a b c u = (rules s).allows b a c u := by
      cases s <;> decide +kernel
    exact fun a _ b c u => h a b c u
  R a b _ := σ (omega ^ frequency a b)
  nz := by
    intro a _ b _ _ _
    exact (map_ne_zero σ).mpr (pow_ne_zero _ (fun e => by simpa [e] using Diagonal.cube))

theorem hexagon (g : Fin 3) : (crossing s σ g).Hexagon D := by
  apply Rules.MonomialCrossing.of_admissible_slots
  intro a ha b c d x y h₁ h₂ h₃ h₄
  change g.castSucc = a at ha
  subst a
  have hx : (rules s).leftValid g.castSucc b c d x := Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩
  have hy : (rules s).rightValid b c g.castSucc d y := Bool.and_eq_true_iff.mpr ⟨h₃,h₄⟩
  rw [Finset.sum_eq_single (through s g d x)]
  · have h := congrArg (fun t => σ (value s t)) (hexagon_num s g b c d x hx y hy)
    simp only [value_times,value_rot,pow_add,value_scale,map_mul,map_ofNat] at h
    simp only [crossing,entry]
    unfold num at h
    linear_combination h / 5184
  · intro z _ ne
    have t := vanishes s g b c d x hx z ne
    unfold num at t
    rw [entry,t]
    simp
  · simp

def central (g : Fin 3) : CategoryTheory.Center (Space s σ) :=
  (crossing s σ g).central D (hexagon s σ g)

end CatLib.IzumiXu.Double
