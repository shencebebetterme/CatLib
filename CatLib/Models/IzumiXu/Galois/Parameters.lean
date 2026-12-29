/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:02:20 +08:00
-/
module

public import CatLib.Models.IzumiXu.Coefficients
import CatLib.NumberTheory.FixedIntegers

/-! # Independent Galois choices for the Izumi–Xu parameters

The loop generates a real quadratic field. After choosing its conjugate,
complex conjugation independently switches the two possible phases.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open Polynomial
set_option maxHeartbeats 650000

variable (s : Branch)

/-- The loop on the positive realization. -/
def d : ℂ := (s.mult:ℂ) + t s

theorem d_sq : d s ^ 2 = s.mult * d s + 3 := by
  have h : (t s:ℂ)^2 = 3 - (s.mult:ℂ) * t s := by exact_mod_cast t_square s
  unfold d
  linear_combination h

theorem d_ne : d s ≠ s.mult - d s := by
  intro h
  have e : (s.mult:ℂ)^2 + 12 = 0 := by
    linear_combination -4 * d_sq s + (2 * d s - s.mult) * h
  cases s <;> norm_num [Branch.mult] at e

theorem omega_ne : omega ≠ -1 - omega := by
  intro h
  have e : (3:ℂ) = 0 := by
    linear_combination 4 * omega_square - (2 * omega + 1) * h
  norm_num at e

theorem phases (z : ℂ) : z ^ 2 = -1 - z ↔ z = omega ∨ z = -1 - omega := by
  constructor
  · intro h
    have f : (z-omega)*(z-(-1-omega)) = 0 := by linear_combination h - omega_square
    exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp
  rintro (rfl|rfl)
  · exact omega_square
  · linear_combination omega_square

theorem dimensions (w : ℂ) : w ^ 2 = s.mult * w + 3 ↔ w = d s ∨ w = s.mult - d s := by
  constructor
  · intro h
    have f : (w-d s)*(w-(s.mult-d s)) = 0 := by linear_combination h - d_sq s
    exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp
  rintro (rfl|rfl)
  · exact d_sq s
  · linear_combination d_sq s

theorem exists_move : ∃ σ : ℂ ≃+* ℂ, σ (d s) ≠ d s := by
  by_contra! fixed
  let u : ℂ := 2*d s - s.mult
  have sq : u^2 = s.mult^2 + (12:ℂ) := by unfold u; linear_combination 4 * d_sq s
  have int : IsIntegral ℤ u := by
    refine ⟨X^2 - C ((s.mult:ℤ)^2 + 12),monic_X_pow_sub_C _ (by decide),?_⟩
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sq]
    norm_num
  obtain ⟨k,hk⟩ := integer_of_fixed_complex int fun σ => by
    change σ.toRingEquiv (2*d s - s.mult) = 2*d s - s.mult
    rw [map_sub,map_mul,map_ofNat,map_natCast,fixed]
  rw [← hk] at sq
  have he : k^2 = (s.mult:ℤ)^2 + 12 := by exact_mod_cast sq
  have pos : (0:ℤ) < k := by
    have eq : (k:ℝ) = 2*((s.mult:ℝ)+t s)-s.mult := by
      unfold u d at hk
      exact_mod_cast hk
    exact_mod_cast (show (0:ℝ) < k by rw [eq]; linarith [t_pos s,Nat.cast_nonneg (α := ℝ) s.mult])
  cases s <;> norm_num [Branch.mult] at he
  · by_cases h : k ≤ 4 <;> nlinarith
  · by_cases h : k ≤ 6 <;> nlinarith

def parameter (σ : ℂ ≃+* ℂ) : ℂ × ℂ := (σ omega,σ (d s))

def Allowed (p : ℂ × ℂ) : Prop :=
  p.1^2 = -1 - p.1 ∧ p.2^2 = s.mult * p.2 + 3

theorem allowed (σ : ℂ ≃+* ℂ) : Allowed s (parameter s σ) := by
  constructor
  · simpa [parameter] using congrArg σ omega_square
  · simpa only [parameter,map_pow,map_add,map_mul,map_natCast,map_ofNat] using congrArg σ (d_sq s)

theorem exists_parameter (p : ℂ × ℂ) (h : Allowed s p) :
    ∃ σ : ℂ ≃+* ℂ, parameter s σ = p := by
  obtain ⟨z,w⟩ := p
  obtain ⟨hz,hw⟩ := h
  change z^2 = -1-z at hz
  change w^2 = s.mult*w+3 at hw
  have ex : ∃ σ : ℂ ≃+* ℂ, σ (d s) = w := by
    rcases (dimensions s w).mp hw with rfl|rfl
    · exact ⟨RingEquiv.refl _,rfl⟩
    obtain ⟨σ,n⟩ := exists_move s
    exact ⟨σ,((dimensions s _).mp (allowed s σ).2).resolve_left n⟩
  obtain ⟨σ,e⟩ := ex
  by_cases ha : σ omega = z
  · exact ⟨σ,Prod.ext ha e⟩
  refine ⟨σ.trans starRingAut,Prod.ext ?_ ?_⟩
  · change star (σ omega) = z
    have c : star omega = -1 - omega := by simp [omega,star_mul']; ring
    rcases (phases _).mp (allowed s σ).1 with b|b <;>
      change σ omega = _ at b <;> rcases (phases z).mp hz with rfl|rfl <;> simp_all
  · change star (σ (d s)) = w
    rw [e]
    rcases (dimensions s w).mp hw with rfl|rfl <;> simp [d]

end CatLib.IzumiXu.Galois
