/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:30:30 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A two-moment bound on the twist-fixed entries of a real column

For β real, the first two moments of β² at the twists compute
the squared norm of (θ⁻¹+1+θ)β. Equality after projection onto the
fixed labels determines the pairing with any further column. This
form of the estimate from Palcoux, *Grothendieck rings of complex
fusion categories, rank 5*, §12.2, p. 22, needs no case split on
the remaining twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open scoped ComplexConjugate Classical

namespace TwistMoment
variable {ι : Type*} [Fintype ι] (t β : ι → ℂ)

omit [Fintype ι] in
def average (i : ι) : ℂ := β i * ((t i)⁻¹ + 1 + t i)

variable (unit : ∀ i, ‖t i‖ = 1) (real : ∀ i, conj (β i) = β i)
include unit

omit [Fintype ι] in
private theorem conjugate (i : ι) : conj (t i) = (t i)⁻¹ := by
  exact (Complex.inv_eq_conj (unit i)).symm

omit [Fintype ι] in
private theorem nz (i : ι) : t i ≠ 0 := by
  exact fun e => by simpa [e] using unit i

include real

omit [Fintype ι] in
private theorem average_real (i : ι) : conj (average t β i) = average t β i := by
  simp only [average,map_mul,map_add,map_inv₀,map_one,real,conjugate t unit,inv_inv]
  ring

private theorem square {s a : ℝ}
    (n : ∑ i, β i ^ 2 = s)
    (one : ∑ i, β i ^ 2 * (t i)⁻¹ = a)
    (two : ∑ i, β i ^ 2 * (t i)^2 = a) :
    ∑ i, (average t β i).re ^ 2 = 3*s + 6*a := by
  have one' := congrArg (starRingEnd ℂ) one
  have two' := congrArg (starRingEnd ℂ) two
  simp only [map_sum,map_mul,map_pow,map_inv₀,real,conjugate t unit,inv_inv,
    Complex.conj_ofReal] at one' two'
  have w (i : ι) : average t β i ^ 2 = 3 * β i ^ 2 + 2 * (β i ^ 2 * (t i)⁻¹) +
      2 * (β i ^ 2 * t i) + β i ^ 2 * t i ^ 2 + β i ^ 2 * ((t i)⁻¹) ^ 2 := by
    unfold average
    field_simp [nz t unit i]
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,fun i => Complex.conj_eq_iff_re.mp (average_real t β unit real i),
    w,Finset.sum_add_distrib,← Finset.mul_sum,n,one,two,one',two']
  ring

theorem pairing (f : ι → ℂ) (fr : ∀ i, conj (f i) = f i)
    (orth : ∑ i, β i * f i = 0) {b : ℝ}
    (one : ∑ i, β i * f i * (t i)⁻¹ = b) :
    ∑ i, average t β i * f i = 2 * b := by
  have one' := congrArg (starRingEnd ℂ) one
  simp only [map_sum,map_mul,map_inv₀,real,fr,conjugate t unit,inv_inv,
    Complex.conj_ofReal] at one'

  have e (i : ι) : average t β i * f i =
      β i * f i * (t i)⁻¹ + β i * f i + β i * f i * t i := by unfold average; ring
  simp only [e,Finset.sum_add_distrib,one,one',orth]
  ring

theorem project {κ : Type*} [Fintype κ] (e : κ ↪ ι) (fixed : ∀ j, t (e j) = 1)
    {s a : ℝ} (n : ∑ i, β i ^ 2 = s)
    (one : ∑ i, β i ^ 2 * (t i)⁻¹ = a)
    (two : ∑ i, β i ^ 2 * (t i)^2 = a) :
    let bound := 9 * ∑ j, (β (e j)).re ^ 2
    bound ≤ 3*s + 6*a ∧
      (bound = 3*s + 6*a → ∀ f : ι → ℂ,
        ∑ i, average t β i * f i = 3 * ∑ j, β (e j) * f (e j)) := by
  intro bound
  let U := Finset.univ.image e
  have selected (j : κ) : average t β (e j) = 3 * β (e j) := by
    rw [average,fixed,inv_one]
    ring
  have q (j : κ) : (average t β (e j)).re ^ 2 = 9 * (β (e j)).re ^ 2 := by
    rw [selected,show (3:ℂ) * β (e j) = β (e j) + β (e j) + β (e j) by ring,
      Complex.add_re,Complex.add_re]
    ring
  have eq : (∑ i ∈ Uᶜ, (average t β i).re ^ 2) + bound = 3*s + 6*a := by
    rw [← square t β unit real n one two,← Finset.sum_compl_add_sum U]
    congr 1
    dsimp only [bound,U]
    rw [Finset.sum_image e.injective.injOn]
    simp only [q,Finset.mul_sum]

  refine ⟨?_,fun h f => ?_⟩
  · rw [← eq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have zero : (∑ i ∈ Uᶜ, (average t β i).re ^ 2) = 0 := by linarith only [eq,h]
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (average t β i).re)).mp zero
  have vanish : ∑ i ∈ Uᶜ, average t β i * f i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Complex.conj_eq_iff_re.mp (average_real t β unit real i),
      sq_eq_zero_iff.mp (z _ hi),Complex.ofReal_zero,zero_mul]
  rw [← Finset.sum_compl_add_sum U,vanish,zero_add]
  dsimp only [U]
  rw [Finset.sum_image e.injective.injOn]
  simp only [selected,mul_assoc,Finset.mul_sum]

end TwistMoment
end CatLib.RankFive.Quadratic
