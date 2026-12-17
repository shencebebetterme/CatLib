/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:30:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularCoordinates

/-! # Integral constants in the mixed-tensor orbit ring

Apply the averaging theorem to the actual product of general linear groups.
For a tuple with integral complete contractions, an integral polynomial
constant on the orbit has integral value, even when the polynomial itself
is not invariant. In particular no element of absolute value less than
one becomes a unit on the orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset MvPolynomial PlacePermutation
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I S : Type*} [Fintype I] [Fintype S] {K : Type*} [Field K] [CharZero K]
    {d : I → ℕ} {p q : S → I → ℕ} {w : AbsoluteValue K ℝ≥0}

theorem mixed_orbit_constant (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime)
    (hwl : w l < 1) {x : Entry d p q → K} (hx : Contractions w x)
    {f : MvPolynomial (Entry d p q) K} (hf : IntegralCoeffs w f)
    {c : K} (hc : ∀ g : GroupTuple d K, eval (act p q g x) f = c) : w c ≤ 1 := by
  apply orbit_constant hw hl hwl (act p q) (act_mul p q) (act_lifts hw) x _ hf hc
  intro r hr hi
  apply of_contractions hw hl hwl hx hr
  intro g hg
  exact hi (fun i => (g i).nonsingInvUnit (isUnit_iff_ne_zero.mpr (hg i)))

section Ring
variable {G ι : Type*} (hw : IsNonarchimedean w) (y : G → ι → K)

omit [CharZero K] in
theorem integral_const {c : K} (hc : w c ≤ 1) : IntegralCoeffs w (C (σ := ι) c) := by
  intro a
  rw [C_apply, coeff_monomial]
  split
  · exact hc
  · simp

/-- The coordinate ring of the schematic closure, given by its image in
the ring of functions on the parameter space. -/
def orbitRing (hw : IsNonarchimedean w) (y : G → ι → K) : Subring (G → K) where
  carrier := {F | ∃ f : MvPolynomial ι K, IntegralCoeffs w f ∧ ∀ g, eval (y g) f = F g}
  zero_mem' := ⟨0, fun a => by simp, by simp⟩
  one_mem' := ⟨C 1, integral_const (by simp), by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, ef⟩ ⟨q, hq, eq⟩
    refine ⟨f + q, fun a => ?_, fun g => by rw [map_add, ef, eq]; rfl⟩
    exact (hw _ _).trans (max_le (hf a) (hq a))
  mul_mem' := by
    rintro _ _ ⟨f, hf, ef⟩ ⟨q, hq, eq⟩
    exact ⟨f * q, hf.mul hq hw, fun g => by rw [map_mul, ef, eq]; rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, ef⟩
    refine ⟨-f, fun a => ?_, fun g => by rw [map_neg, ef]; rfl⟩
    have hn (z : K) : w (-z) = w z := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp ?_
      rw [← map_pow, ← map_pow, neg_sq]
    simpa [hn] using hf a

omit [CharZero K] in
theorem orbit_const {c : K} (hc : w c ≤ 1) : (fun _ : G => c) ∈ orbitRing hw y :=
  ⟨C c, integral_const hc, fun _ => eval_C c⟩

omit [CharZero K] in
theorem orbit_entry (i : ι) : (fun g : G => y g i) ∈ orbitRing hw y :=
  ⟨X i, IntegralCoeffs.var _, fun _ => eval_X _⟩

end Ring

theorem orbit_constants (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime)
    (hwl : w l < 1) {x : Entry d p q → K} (hx : Contractions w x) (c : K) :
    (fun _ => c) ∈ orbitRing hw (fun g : GroupTuple d K => act p q g x) ↔ w c ≤ 1 := by
  refine ⟨?_, orbit_const hw _⟩
  rintro ⟨f, hf, he⟩
  exact mixed_orbit_constant hw hl hwl hx hf he

end CatLib.Frobenius.Reynolds
