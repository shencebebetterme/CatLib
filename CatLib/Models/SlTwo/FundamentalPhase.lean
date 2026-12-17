/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:49:57 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahFundamentalBasic

/-! # Exchange phases on the fundamental fusion paths

Write `q = exp(π i / (k+2))`. The two possible middle crossings differ by
`-q^(b+1)`. After factoring out the upper crossing, each scalar hexagon is
an instance of `[m+n] = q^m [n] + q^(-n) [m]`.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo

/-- The phase `qⁿ` in the symmetric quantum-integer convention. -/
def qPhase (k n : ℕ) : ℂ :=
  Complex.exp (((Real.pi * (n : ℝ) / ((k : ℝ) + 2) : ℝ) : ℂ) * Complex.I)

theorem qPhase_add (k m n : ℕ) : qPhase k (m+n) = qPhase k m * qPhase k n := by
  simp only [qPhase, Nat.cast_add, mul_add, add_div, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem qPhase_ne_zero (k n : ℕ) : qPhase k n ≠ 0 := Complex.exp_ne_zero _

/-- Complex quantum addition in the real sine convention. -/
theorem qNumber_phase_add (k m n : ℕ) :
    (qNumber k (m+n) : ℂ) =
      qPhase k m * (qNumber k n : ℂ) + (qPhase k n)⁻¹ * (qNumber k m : ℂ) := by
  have trig (x y : ℝ) :
      (Real.sin (x+y) : ℂ) = Complex.exp ((x : ℂ) * Complex.I) * (Real.sin y : ℂ) +
        (Complex.exp ((y : ℂ) * Complex.I))⁻¹ * (Real.sin x : ℂ) := by
    rw [Real.sin_add, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  simp only [qNumber, qPhase, Nat.cast_add, mul_add, add_div, Complex.ofReal_div, trig]
  ring

theorem qNumber_mul_phase (k m n : ℕ) :
    (qNumber k (m+n) : ℂ) * qPhase k n =
      qPhase k (m+n) * (qNumber k n : ℂ) + (qNumber k m : ℂ) := by
  rw [qNumber_phase_add, qPhase_add]
  field_simp [qPhase_ne_zero]

namespace Racah

/-- The three lengths at the central vertex satisfy
`a+1=t+r, b+1=s+r, d+1=s+t` and `p+1=s+t+r`. -/
structure FundamentalFrame (k a b d p s t r : ℕ) : Prop where
  A : a+1 = t+r
  B : b+1 = s+r
  D : d+1 = s+t
  P : p+1 = s+t+r
  bound : p ≤ k+1

variable {k a b d p s t r : ℕ}

/-- The common quarter-Casimir exponential `exp(π i x / (4(k+2)))`. -/
def phase (k : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * x / (4 * ((k : ℂ) + 2)))

theorem phase_add (k : ℕ) (x y : ℂ) : phase k (x+y) = phase k x * phase k y := by
  rw [phase, phase, phase, mul_add, add_div, Complex.exp_add]

theorem phase_neg (k : ℕ) (x : ℂ) : phase k (-x) = (phase k x)⁻¹ := by
  rw [phase, phase, mul_neg, neg_div, Complex.exp_neg]

theorem phase_four (k n : ℕ) : phase k (4 * (n : ℂ)) = qPhase k n := by
  unfold phase qPhase
  congr 1
  push_cast
  have hk : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  field_simp

/-- The Casimir numerator on a weight written as twice the spin. -/
def cas (n : ℕ) : ℂ := (n : ℂ) * ((n : ℂ) + 2)

/-- The upper crossing evaluated formally at `b+1`, even at the level boundary. -/
def upperPhase (k a b d r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * phase k (cas d - cas a - cas (b+1))

theorem crossing_eq_phase {a b c : Weight k} (h : (channels k).allows a b c) :
    crossing k a b c =
      (-1 : ℂ)^((a.val+b.val-c.val)/2) * phase k (cas c - cas a - cas b) := by
  rw [crossing, ite_eq_left h, sub_eq_add_neg, sub_eq_add_neg, phase_add, phase_add,
    phase_neg, phase_neg, div_eq_mul_inv, mul_inv]
  change _ * phase k (cas c) * ((phase k (cas a))⁻¹ * (phase k (cas b))⁻¹) = _
  ring

theorem crossing_upper {a b d l : Weight k} (fr : FundamentalFrame k a b d p s t r)
    (hal : (channels k).allows a l d) (hl : l.val = b.val + 1) :
    crossing k a l d = upperPhase k a b d r := by
  obtain ⟨_, _, _, _, _⟩ := fr
  rw [crossing_eq_phase hal, show (a.val+l.val-d.val)/2 = r by omega, hl]
  rfl

theorem crossing_lower {a b d l : Weight k} (fr : FundamentalFrame k a b d p s t r)
    (hal : (channels k).allows a l d) (hl : l.val + 1 = b.val) :
    crossing k a l d = -(qPhase k (b.val+1) * upperPhase k a b d r) := by
  obtain ⟨_, _, _, _, _⟩ := fr
  have hn : (a.val + l.val - d.val) / 2 + 1 = r := by
    rw [allows_iff, fusion_eq_one_iff] at hal
    omega
  have hx : cas d - cas a - cas l =
      4 * ((b.val + 1 : ℕ) : ℂ) + (cas d - cas a - cas (b.val+1)) := by
    unfold cas
    rw [← hl]
    push_cast
    ring
  rw [crossing_eq_phase hal, hx, phase_add, phase_four, upperPhase, ← hn, pow_succ]
  ring

/-- Relative phases for the four choices of `i=d±1` and `j=a±1`. -/
def relativePhase (k p s t r : ℕ) (lowI lowJ : Prop) [Decidable lowI] [Decidable lowJ] : ℂ :=
  if lowI then (if lowJ then -(qPhase k t)⁻¹ else qPhase k r)
  else (if lowJ then qPhase k s else -qPhase k (p+1))

private theorem cas_down {n m : ℕ} (h : m+1 = n) :
    cas m = cas n - (2*(n:ℂ)+1) := by
  rw [← h]
  unfold cas
  push_cast
  ring

private theorem cas_up {n m : ℕ} (h : m = n+1) :
    cas m = cas n + (2*(n:ℂ)+3) := by
  rw [h]
  unfold cas
  push_cast
  ring

/-- Factoring the upper middle crossing out of the two exterior crossings
leaves one of four signed powers of `q`. -/
theorem crossing_product {a b d i j u : Weight k} (fr : FundamentalFrame k a b d p s t r)
    (hu : u.val = 1) (hi : i.val+1 = d.val ∨ i.val = d.val+1)
    (hj : j.val+1 = a.val ∨ j.val = a.val+1)
    (hab : (channels k).allows a b i) (haj : (channels k).allows a u j) :
    crossing k a b i * crossing k a u j = upperPhase k a b d r *
      relativePhase k p s t r (i.val < d.val) (j.val < a.val) := by
  have ha : (a.val:ℂ)+1 = (t:ℂ)+r := by exact_mod_cast fr.A
  have hb : (b.val:ℂ)+1 = (s:ℂ)+r := by exact_mod_cast fr.B
  have hd : (d.val:ℂ)+1 = (s:ℂ)+t := by exact_mod_cast fr.D
  have hp : (p:ℂ)+1 = (s:ℂ)+t+r := by exact_mod_cast fr.P
  rw [crossing_eq_phase hab, crossing_eq_phase haj, mul_mul_mul_comm, ← phase_add,
    hu, show cas 1 = 3 by norm_num [cas], upperPhase, cas_up (show b.val+1 = b.val+1 from rfl)]
  have hleft : i.val+1 = d.val → (a.val+b.val-i.val)/2 = r := by
    obtain ⟨_, _, _, _, _⟩ := fr
    omega
  have hright : i.val = d.val+1 → (a.val+b.val-i.val)/2+1 = r := by
    rw [allows_iff, fusion_eq_one_iff] at hab
    obtain ⟨_, _, _, _, _⟩ := fr
    omega
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · have hex : cas i - cas a - cas b + (cas j - cas a - 3) =
        (cas d - cas a - (cas b + (2*(b.val:ℂ)+3))) + -(4*(t:ℂ)) := by
      rw [cas_down hi, cas_down hj]
      linear_combination -2*ha + 2*hb - 2*hd
    rw [relativePhase, ite_eq_left (by omega), ite_eq_left (by omega), hex, phase_add,
      phase_neg, phase_four, hleft hi, show (a.val+1-j.val)/2 = 1 by omega]
    ring
  · have hex : cas i - cas a - cas b + (cas j - cas a - 3) =
        (cas d - cas a - (cas b + (2*(b.val:ℂ)+3))) + 4*(r:ℂ) := by
      rw [cas_down hi, cas_up hj]
      linear_combination 2*ha + 2*hb - 2*hd
    rw [relativePhase, ite_eq_left (by omega), ite_eq_right (by omega), hex, phase_add,
      phase_four, hleft hi, show (a.val+1-j.val)/2 = 0 by omega]
    ring
  · have hex : cas i - cas a - cas b + (cas j - cas a - 3) =
        (cas d - cas a - (cas b + (2*(b.val:ℂ)+3))) + 4*(s:ℂ) := by
      rw [cas_up hi, cas_down hj]
      linear_combination -2*ha + 2*hb + 2*hd
    rw [relativePhase, ite_eq_right (by omega), ite_eq_left (by omega), hex, phase_add,
      phase_four, ← hright hi, pow_succ, show (a.val+1-j.val)/2 = 1 by omega]
    ring
  · have hex : cas i - cas a - cas b + (cas j - cas a - 3) =
        (cas d - cas a - (cas b + (2*(b.val:ℂ)+3))) + 4*((p+1:ℕ):ℂ) := by
      rw [cas_up hi, cas_up hj]
      push_cast
      linear_combination 2*ha + 2*hb + 2*hd - 4*hp
    rw [relativePhase, ite_eq_right (by omega), ite_eq_right (by omega), hex, phase_add,
      phase_four, ← hright hi, pow_succ, show (a.val+1-j.val)/2 = 0 by omega]
    ring

end Racah
end CatLib.SlTwo
