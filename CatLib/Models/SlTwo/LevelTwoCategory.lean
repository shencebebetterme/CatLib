/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:30:50 +08:00
-/
module

public import CatLib.Models.SlTwo.Category
public import CatLib.FusionCategory.FusionChannels.ParityRecoupling
public import CatLib.Models.SlTwo.LowLevels
public import CatLib.Models.Ising.Unitary
public import CatLib.Models.Ising.UnitaryCoefficients

/-! # The modular tensor category at level two

Conjugate the Ising exchange and twist its coefficients by the semion on the
parity grading. This changes the three-spin vacuum entry to `-1/√2` and the
spin twist to `exp(3πi/8)`. The parity cocycle preserves the pentagon, and
the scalar semion hexagon accounts for the change in the exchange.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open CatLib.FusionChannels.Recoupling
namespace CatLib.SlTwo.LevelTwo

/-- In increasing order of weight the three lines are `𝟙, σ, ψ`. -/
def label : Weight 2 ≃ Ising.Label := Equiv.swap 1 2

theorem allows_label (a b c : Weight 2) :
    (channels 2).allows a b c = Ising.channels.allows (label a) (label b) (label c) := by
  decide +revert

/-- The spin is odd, the vacuum and fermion are even. -/
def parity (a : Ising.Label) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if a = 2 then 1 else 0)

theorem parity_mul (a b c : Ising.Label) (h : Ising.channels.allows a b c) :
    parity c = parity a * parity b := by
  revert h
  decide +revert

/-- The signed Hadamard matrix is the three-spin change of basis in this gauge. -/
def signed : Ising.channels.Recoupling ℂ :=
  Ising.recoupling.parityTwist parity rfl parity_mul

theorem signed_reflection (a b c d x y : Ising.Label) :
    signed.F a b c d x y = signed.F c b a d y x := by
  have hs : paritySign (parity a) (parity b) (parity c) =
      paritySign (parity c) (parity b) (parity a) := by
    simp only [paritySign, parityAssociator, and_comm, and_assoc]
  have h : Ising.fSymbol a b c d x y = Ising.fSymbol c b a d y x := by
    clear hs
    decide +revert
  simp only [signed, parityTwist, Ising.recoupling, Ising.associator, hs, h]

theorem signed_real (a b c d x y : Ising.Label) :
    star (signed.F a b c d x y) = signed.F a b c d x y := by
  simp only [signed, parityTwist, star_mul', RankThree.ising_associator_real]
  unfold paritySign parityAssociator
  split <;> simp

private theorem conjugate_hexagon (a b c d i j : Ising.Label) :
    ∑ l, Ising.recoupling.F a b c d i l * star (Ising.braiding a l d) *
      Ising.recoupling.F b c a d l j =
    star (Ising.braiding a b i) * Ising.recoupling.F b a c d i j * star (Ising.braiding a c j) := by
  have h := congrArg star (Ising.hexagon a b c d i j)
  have hr (a b c d x y : Ising.Label) :
      star (Ising.associator a b c d x y) = Ising.associator a b c d x y :=
    RankThree.ising_associator_real a b c d x y
  simpa only [star_sum, star_mul', hr, Ising.recoupling] using h

private theorem halfTwist_fermion : halfTwist 2 2 = Complex.I := by
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  rw [halfTwist]
  congr 1
  norm_num
  ring

private theorem zeta_four : Ising.ζ ^ 4 = Complex.I := by
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  rw [Ising.ζ, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The Casimir formula for the exchange agrees on every channel with the
conjugate Ising exchange times `i` when both input weights are odd. -/
theorem crossing_eq (a b c : Weight 2) :
    crossing 2 a b c = parityPhase (parity (label a)) (parity (label b)) *
      star (Ising.braiding (label a) (label b) (label c)) := by
  by_cases h : (channels 2).allows a b c
  · have hi : Ising.fusion (label a) (label b) (label c) := (allows_label a b c).symm.trans h
    rw [crossing, ite_eq_left h, Ising.braiding_phase _ _ _ hi, ← div_eq_mul_inv,
      div_eq_div_iff (mul_ne_zero (halfTwist_ne_zero _ _) (halfTwist_ne_zero _ _))
        ((Ising.braiding_supported _ _ _).mpr hi)]
    simp only [Ising.braiding, Ising.rSymbol, hi, ite_true, Ising.value, pow_zero, one_mul]
    have valid : (a = 0 ∧ c = b) ∨ (b = 0 ∧ c = a) ∨
        (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨
        (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 0) := by
      clear hi
      revert h
      decide +revert
    rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp [Ising.exchangeExponent, parityPhase, parity, show label 0 = 0 by decide]
    · simp [Ising.exchangeExponent, parityPhase, parity, show label 0 = 0 by decide]
    all_goals
      norm_num [label, Equiv.swap_apply_def, Ising.exchangeExponent, parityPhase, parity,
        halfTwist_fermion, ← sq, halfTwist_sq, twist_level_two_spin, ← zeta_four,
        show Ising.ζ ^ 15 = Ising.ζ ^ 8 * Ising.ζ ^ 7 by ring,
        show Ising.ζ ^ 12 = Ising.ζ ^ 8 * Ising.ζ ^ 4 by ring, Ising.ζ_pow_eight]
    all_goals ring_nf
    all_goals rw [Ising.ζ_pow_eight]
  · have hr : Ising.braiding (label a) (label b) (label c) = 0 := by
      by_contra hr
      exact h ((allows_label a b c).trans ((Ising.braiding_supported _ _ _).mp hr))
    simp [hr, crossing_zero 2 a b c h]

/-- The simple dimensions agree with those of Ising in the order `1, √2, 1`. -/
theorem qdim_eq (a : Weight 2) : (qdim 2 a : ℂ) = Ising.dimension (label a) := by
  have h (j : Weight 2) : 2 * (sineMatrix 2 0 j : ℂ) = Ising.dimension (label j) := by
    have he := slTwoS_level_two_eq_ising 0 j
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at he
    refine he.trans ?_
    clear he
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by decide +revert) with rfl | rfl | rfl <;>
      norm_num [label, Equiv.swap_apply_def, Ising.S, Ising.dimension]
  have h₀ := h 0
  rw [show label 0 = 0 by decide, show Ising.dimension 0 = 1 by simp [Ising.dimension]] at h₀
  rw [qdim_def, sMatrix_def, Complex.ofReal_div, ← h]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (sineMatrix_zero_zero_ne_zero 2))).mpr
    (by linear_combination -(sineMatrix 2 0 a : ℂ) * h₀)

/-- The verified recoupling coefficients for `SU(2)₂`. -/
def data : RecouplingData 2 where
  F a b c d x y := signed.F (label a) (label b) (label c) (label d) (label x) (label y)
  supported a b c d x y h := by
    simp only [allows_label]
    exact signed.supported _ _ _ _ _ _ h
  reflection a b c d x y := signed_reflection _ _ _ _ _ _
  rows a b c d x y := by
    refine (Equiv.sum_comp label (fun z ↦ signed.F (label a) (label b) (label c) (label d)
      (label x) z * signed.F (label a) (label b) (label c) (label d) (label y) z)).trans ?_
    simp only [signed.rows, label.injective.eq_iff, allows_label]
  triangle a b d h := by
    rw [show label 0 = Ising.channels.unit by decide]
    exact signed.triangle _ _ _ ((allows_label a b d).symm.trans h)
  pentagon a b c d e x u z t := by
    have h := signed.pentagon (label a) (label b) (label c) (label d) (label e)
      (label x) (label u) (label z) (label t)
    exact (Equiv.sum_comp label _).trans h
  hexagon a b c d i j := by
    simp only [crossing_eq]
    have h := Ising.recoupling.parityTwist_hexagon parity rfl parity_mul
      (fun u v w ↦ star (Ising.braiding u v w)) conjugate_hexagon
      (label a) (label b) (label c) (label d) (label i) (label j)
    exact (Equiv.sum_comp label _).trans h
  vacuum a := by
    rw [qdim_eq, show label 0 = 0 by decide]
    change _ * (paritySign (parity (label a)) _ _ * Ising.associator _ _ _ _ 0 0) = _
    rw [mul_left_comm, Ising.dimension_mul_F, mul_one]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by decide +revert) with rfl | rfl | rfl <;>
      norm_num [paritySign, parityAssociator, parity, label, Equiv.swap_apply_def]

/-- The modular tensor category `SU(2)₂` with spin twist `exp(3πi/8)`. -/
abbrev Category := data.Category

/-- The parity cocycle preserves the real gauge. -/
theorem data_real (a b c d x y : Weight 2) :
    star (data.F a b c d x y) = data.F a b c d x y :=
  signed_real (label a) (label b) (label c) (label d) (label x) (label y)

/-- The spin line `σ = V₁`. -/
abbrev spin : Category := data.line 1

/-- The fermion `ψ = V₂`. -/
abbrev fermion : Category := data.line 2

attribute [local instance] Abelian.hasFiniteBiproducts

open CategoryTheory.Limits in
/-- The two distinct channels of the spin square give `σ ⊗ σ ≅ 𝟙 ⊞ ψ`. -/
def spinSquare : spin ⊗ spin ≅ 𝟙_ Category ⊞ fermion :=
  (channels 2).lineTensorIsoBiprod (k := ℂ) 1 1 0 2 (by decide) (by decide)

/-- The categorical spin twist is the cube of the Ising spin twist. -/
theorem twist_spin : data.ribbon.θ.hom.app spin = Ising.ζ ^ 3 • 𝟙 spin := by
  rw [show Ising.ζ ^ 3 = twist 2 1 by rw [twist_level_two_spin, Ising.twist_spin]]
  exact data.twist_line 1

/-- Modularity of the level-two ribbon, with no recoupling assumptions. -/
theorem modular : data.ribbon.IsModular ℂ := data.modular

end CatLib.SlTwo.LevelTwo
