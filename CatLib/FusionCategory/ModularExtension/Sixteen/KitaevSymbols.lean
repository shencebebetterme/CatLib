/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:34:02 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Sixteen.KitaevHexagon

/-!
# The Ising gauge, signs and spin

Kitaev's exchange scalars agree with the standard Ising symbols at a phase
`θ` exactly when `θ² = κ exp(i απ/4)`, with `α` and `κ` signs. On solutions
the corresponding fusion data are unitary and the normalized exchange trace
recovers the phase.

The statement follows quantum-topology 4934c65, R0489, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.Sixteen.Kitaev
open FSymbol MinimalExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "𝟙ᵢ" => (some 1 : IsingLabel)
local notation "ψ" => isingFermion
local notation "σ" => (none : IsingLabel)
local notation "N" => (TambaraYamagami.fusion (A := Multiplicative (ZMod 2)))
local notation "d" => (Real.sqrt 2 : ℂ)

/-- The exchange amplitudes in Kitaev's gauge. The group-sector entries
are independent of all three parameters. -/
def exchange (θ α κ : ℂ) : RSymbols
  | some a, none, none => if a = 1 then 1 else -Complex.I * α
  | none, some a, none => if a = 1 then 1 else -Complex.I * α
  | none, none, some a => if a = 1 then κ * θ⁻¹ else κ * θ ^ 3
  | a, b, c => isingR θ a b c

variable {θ α κ : ℂ}

theorem phase_formula (hα : α ^ 2 = 1) :
    Complex.exp (Complex.I * α * Real.pi / 4) = (1 + Complex.I * α) / d := by
  have e (x : ℝ) : Complex.exp (x * Complex.I) =
      (Real.cos x : ℂ) + Real.sin x * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rcases sq_eq_one_iff.mp hα with a|a
  · rw [a, show Complex.I * 1 * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, e, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rw [eq_div_iff ofReal_sqrt_two_ne_zero]
    linear_combination (1 + Complex.I) / 2 * ofReal_sqrt_two_sq
  · rw [a, show Complex.I * -1 * Real.pi / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rw [eq_div_iff ofReal_sqrt_two_ne_zero]
    linear_combination (1 - Complex.I) / 2 * ofReal_sqrt_two_sq

/-- The phase equation fixes the two signs uniquely, without choosing a square root. -/
theorem phase_iff (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1) :
    θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4) ↔
      θ ^ 8 = -1 ∧ θ ^ 4 = Complex.I * α ∧ κ / d = isingTau θ := by
  rw [phase_formula hα, ← mul_div_assoc, eq_div_iff ofReal_sqrt_two_ne_zero]
  constructor
  · intro h
    have e := congrArg (· ^ 2) h
    rw [mul_pow, ofReal_sqrt_two_sq, mul_pow, hκ, add_sq, mul_pow, Complex.I_sq, hα] at e
    have t : θ ^ 4 = Complex.I * α := by linear_combination e / 2
    have o : θ ^ 8 = -1 := by
      rw [show 8 = 4 * 2 by decide, pow_mul, t, mul_pow, Complex.I_sq, hα, mul_one]
    refine ⟨o,t,?_⟩
    rw [← t] at h
    rw [div_eq_iff ofReal_sqrt_two_ne_zero, isingTau]
    linear_combination (θ ^ 4 - 1) / 2 * h + κ / 2 * o
  · rintro ⟨e, t, k⟩
    rw [← t]
    rw [div_eq_iff ofReal_sqrt_two_ne_zero, isingTau] at k
    rw [k]
    linear_combination θ ^ 2 * d / 2 * e

private theorem vac (hθ : θ ^ 8 = -1) (hκ : κ / d = isingTau θ) :
    κ * θ⁻¹ = isingR θ σ σ 𝟙ᵢ := by
  rw [div_eq_iff ofReal_sqrt_two_ne_zero, mul_comm] at hκ
  rw [hκ]
  exact (isingR_vacuum ⟨θ,hθ⟩).symm

theorem exchange_eq (hθ : θ ^ 8 = -1) (hα : θ ^ 4 = Complex.I * α)
    (hκ : κ / d = isingTau θ) : exchange θ α κ = isingR θ := by
  have v := vac hθ hκ
  simp only [isingR, ite_true] at v
  have f : κ * θ ^ 3 = (θ + θ ^ 5) / d := by
    rw [div_eq_iff ofReal_sqrt_two_ne_zero] at hκ
    rw [hκ, isingTau, eq_div_iff ofReal_sqrt_two_ne_zero]
    linear_combination (θ ^ 2 - θ ^ 6) * θ ^ 3 / 2 * ofReal_sqrt_two_sq - θ * hθ
  funext a b c
  cases a <;> cases b <;> cases c <;>
    simp [exchange, isingR, neg_mul, hα, v, f]

/-- The canonical Ising solution for a prescribed phase, including
the sign of the associator. -/
theorem phase_exists (hθ : θ ^ 8 = -1) :
    ∃ α κ : ℂ, α ^ 2 = 1 ∧ κ ^ 2 = 1 ∧ θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4) := by
  let α := -Complex.I * θ ^ 4
  let κ := isingSign ⟨θ,hθ⟩
  have a : α ^ 2 = 1 := by
    rw [show α = _ from rfl, mul_pow, neg_sq, Complex.I_sq, ← pow_mul, show 4 * 2 = 8 by decide, hθ]
    norm_num
  have k : κ ^ 2 = 1 := sq_eq_one_iff.mpr (isingSign_eq_or ⟨θ,hθ⟩)
  refine ⟨α, κ, a, k, (phase_iff a k).mpr ⟨hθ, ?_, ?_⟩⟩
  · dsimp [α]
    linear_combination θ ^ 4 * Complex.I_sq
  · rw [div_eq_iff ofReal_sqrt_two_ne_zero, mul_comm]
    rfl

/-- Every solution of the two hexagons is in Kitaev's list. -/
theorem complete (hκ : κ ^ 2 = 1) {R R' : RSymbols}
    (hex : HexagonForward (associator κ) R) (hex' : HexagonForward (associator κ) R')
    (inv : IsInverseBraiding N R R') :
    ∃ θ α : ℂ, θ ^ 8 = -1 ∧ α ^ 2 = 1 ∧
      θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4) ∧
      ∀ a b c, N a b c → R a b c = exchange θ α κ a b c := by
  obtain ⟨θ,t,q,r,_⟩ := classify hκ hex hex' inv
  obtain ⟨α,k,a,b,e⟩ := phase_exists t
  have ⟨_,u,v⟩ := (phase_iff a b).mp e
  have eq : k = κ := ((div_eq_iff ofReal_sqrt_two_ne_zero).mp v).trans
    ((div_eq_iff ofReal_sqrt_two_ne_zero).mp q).symm
  subst k
  refine ⟨θ,α,t,a,e,?_⟩
  rwa [exchange_eq t u v]

/-- Pentagon and both hexagons hold precisely at the phases allowed by Kitaev. -/
theorem coherent_iff (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1) :
    (Pentagon (associator κ) ∧ HexagonForward (associator κ) (exchange θ α κ) ∧
      ∃ R', IsInverseBraiding N (exchange θ α κ) R' ∧ HexagonForward (associator κ) R') ↔
    θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4) := by
  rw [phase_iff hα hκ]
  constructor
  · rintro ⟨_, h, R', i, h'⟩
    obtain ⟨ξ,t,k,r,_⟩ := classify hκ h h' i
    have v := r σ σ 𝟙ᵢ (by decide)
    rw [← vac t k] at v
    have nz : κ ≠ 0 := by intro eq; rw [eq] at hκ; norm_num at hκ
    change κ * θ⁻¹ = _ at v
    have eq := inv_injective (mul_left_cancel₀ nz v)
    subst ξ
    refine ⟨t,?_,k⟩
    have f := r ψ σ σ (by decide)
    simp only [exchange, isingR, ofAdd_one_ne_one, ite_false, neg_mul, neg_inj] at f
    exact f.symm
  · rintro ⟨t,a,k⟩
    rw [exchange_eq t a k, associator, k]
    have e := isingExtensionData t
    exact ⟨e.coherent.2.1, e.hexagon, _, e.inverse, e.hexagon_inv⟩

/-- Valid signs give genuinely unitary ribbon data, including the
conjugate inverse associator and inverse braiding. -/
theorem extensionData (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (e : θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4)) :
    IsExtensionData N (associator κ)
      (TambaraYamagami.fSymbolInv (fun a b => isingChar a b) (κ / d))
      𝟙ᵢ (exchange θ α κ) (fun s t u => starRingEnd ℂ (exchange θ α κ t s u)) ψ := by
  obtain ⟨t, a, k⟩ := (phase_iff hα hκ).mp e
  rw [exchange_eq t a k, associator, k]
  exact isingExtensionData t

/-- The inverse norm of the vacuum entry of the recoupling matrix is
the quantum dimension of the self-dual spin object. -/
theorem spin_dimension (hκ : κ ^ 2 = 1) :
    ‖associator κ σ σ σ σ 𝟙ᵢ 𝟙ᵢ‖⁻¹ = Real.sqrt 2 := by
  have h : ‖κ‖ = 1 := by rcases sq_eq_one_iff.mp hκ with rfl|rfl <;> simp
  simp [associator, TambaraYamagami.fSymbol, h, Real.sqrt_nonneg]

/-- The Frobenius–Schur indicator, the phase of that entry, is precisely `κ`. -/
theorem spin_indicator (hκ : κ ^ 2 = 1) :
    (‖associator κ σ σ σ σ 𝟙ᵢ 𝟙ᵢ‖⁻¹ : ℝ) * associator κ σ σ σ σ 𝟙ᵢ 𝟙ᵢ = κ := by
  rw [spin_dimension hκ]
  simp [associator, TambaraYamagami.fSymbol, mul_div_cancel₀ _ ofReal_sqrt_two_ne_zero]

/-- The two spin exchange eigenvalues and their normalized trace, the
topological spin. Both outgoing channels are invertible. -/
theorem spin (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (e : θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4)) :
    exchange θ α κ σ σ 𝟙ᵢ = θ * Complex.exp (-(Complex.I * α * Real.pi / 4)) ∧
    exchange θ α κ σ σ ψ = θ * Complex.exp (Complex.I * α * Real.pi / 4) ∧
    (exchange θ α κ σ σ 𝟙ᵢ + exchange θ α κ σ σ ψ) / d = θ := by
  obtain ⟨t,a,k⟩ := (phase_iff hα hκ).mp e
  have nz : θ ≠ 0 := by intro z; rw [z] at t; norm_num at t
  have b : Complex.exp (Complex.I * α * Real.pi / 4) = κ * θ ^ 2 := by
    rw [e, ← mul_assoc, ← pow_two, hκ, one_mul]
  refine ⟨?_,?_,?_⟩
  · simp only [exchange, ite_true, Complex.exp_neg, b]
    field_simp
    rcases sq_eq_one_iff.mp hκ with t|t <;> rw [t] <;> norm_num
  · simp only [exchange, ofAdd_one_ne_one, ite_false, b]
    ring
  · rw [exchange_eq t a k]
    simp only [isingR, ofAdd_one_ne_one, ite_false, ite_true]
    rw [div_eq_iff ofReal_sqrt_two_ne_zero, ← add_div, div_eq_iff ofReal_sqrt_two_ne_zero]
    linear_combination -θ * ofReal_sqrt_two_sq

end CatLib.TensorCategory.Sixteen.Kitaev
