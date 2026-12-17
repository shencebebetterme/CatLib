/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:00:12 +08:00
-/
module

public import CatLib.Modular.VafaCasimir

/-! # From all characters to the twist period

Let f be a formal codegree. The integral Vafa equation gives both
f²χ(i)/N and f²χ(i*)/N integral for N the order of θᵢ. Multiply these
two quotients by (D/f)⁵ and sum over the characters. Column orthogonality
then gives D⁵/N². This avoids assuming D/dᵢ² integral for a simple object
in a degenerate braided category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Vafa
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k]

/-- Bézout combines two algebraic-integer divisibilities. -/
theorem integral_div_lcm {x : k} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ia : IsIntegral ℤ (x / a)) (ib : IsIntegral ℤ (x / b)) :
    IsIntegral ℤ (x / (Nat.lcm a b : ℕ)) := by
  have hl : (Nat.lcm a b : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero ha hb)
  have eq : ((a : k) * (a.gcdA b : k) + (b : k) * (a.gcdB b : k)) *
      (Nat.lcm a b : k) = (a : k) * b := by
    have w := Nat.gcd_eq_gcd_ab a b
    have w' : (a.gcd b : k) = (a : k) * (a.gcdA b : k) + (b : k) * (a.gcdB b : k) := by
      exact_mod_cast w
    rw [← w', ← Nat.cast_mul, Nat.gcd_mul_lcm, Nat.cast_mul]
  have h : x / (Nat.lcm a b : ℕ) =
      (a.gcdA b : k) * (x / b) + (a.gcdB b : k) * (x / a) := by
    have : (a : k) ≠ 0 := Nat.cast_ne_zero.mpr ha
    have : (b : k) ≠ 0 := Nat.cast_ne_zero.mpr hb
    field_simp
    linear_combination -x * eq
  rw [h]
  exact ((isIntegral_intCast (a.gcdA b)).mul ib).add ((isIntegral_intCast (a.gcdB b)).mul ia)

/-- A common multiple of finitely many positive orders is divisible by their lcm. -/
theorem integral_div_period {I : Type*} [Fintype I] [Nonempty I] (x : k) (N : I → ℕ)
    (hn : ∀ i, N i ≠ 0) (h : ∀ i, IsIntegral ℤ (x / N i)) :
    IsIntegral ℤ (x / (Finset.univ.lcm N : ℕ)) := by
  have hx : IsIntegral ℤ x := by
    let i := Classical.arbitrary I
    have w := (h i).mul (isIntegral_natCast (N i))
    rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hn i))] at w
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s _ ih =>
    rw [Finset.lcm_insert]
    exact integral_div_lcm (hn i) (Finset.lcm_ne_zero_iff.mpr (fun j _ => hn j)) (h i) ih

variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n} (h : t.Laws u d)
    (sym : ∀ i j p, t i j p = t j i p)
    {G : Type*} [CommGroup G] (θ : Fin n → G) (vafa : Equations t θ)
    (dual : ∀ i, θ (d i) = θ i) (finite : ∀ i, IsOfFinOrder (θ i))

include sym vafa dual finite in
/-- Formal-codegree divisibility suffices for the premodular period bound. -/
theorem period_of_codegrees [IsAlgClosed k] (z : k)
    (codes : ∀ χ : h.regularAlgebra →+* k, χ h.casimirElement ≠ 0 →
      IsIntegral ℤ (z ^ 2 / χ h.casimirElement)) :
    IsIntegral ℤ (z ^ 5 / (Finset.univ.lcm (fun i => orderOf (θ i)) : ℕ)) := by
  let := h.commRingOfSymmetric sym
  let := Module.Finite.of_basis h.basis
  let : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨χ, nz, orth⟩ := h.basedRingData.exists_orthogonal_characters k h.basedRingData_isFusion.2
  let f (j) := χ j h.casimirElement
  have fn (j) : f j ≠ 0 := by
    dsimp only [f]
    rw [h.character_casimir sym]
    exact nz j
  have ann (i j) : IsIntegral ℤ (f j ^ 2 * χ j (h.basis i) / (orderOf (θ i) : ℕ)) := by
    obtain ⟨x, hx⟩ := h.twistOrder_dvd_casimir_sq sym θ vafa i
    have w := congrArg (χ j) hx
    rw [map_mul, map_pow, map_mul, map_natCast] at w
    dsimp [f]
    rw [w, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (finite i).orderOf_pos.ne')]
    exact (IsIntegral.of_finite ℤ x).map (χ j).toIntAlgHom
  refine integral_div_period _ _ (fun i => (finite i).orderOf_pos.ne') (fun i => ?_)
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have col : ∑ j, χ j (h.basis i) * χ j (h.basis (d i)) / f j = 1 := by
    simp_rw [f, h.character_casimir sym]
    exact orth i
  rw [← mul_one ((z ^ 5 / (orderOf (θ i) : ℕ)) ^ 2), ← col, Finset.mul_sum]
  apply IsIntegral.sum
  intro j _
  have a := ann (d i) j
  rw [dual] at a
  have b := ((ann i j).mul a).mul ((codes (χ j) (fn j)).pow 5)
  change IsIntegral ℤ (_ * (z ^ 2 / f j) ^ 5) at b
  convert b using 1
  have := fn j
  have : (orderOf (θ i) : k) ≠ 0 := Nat.cast_ne_zero.mpr (finite i).orderOf_pos.ne'
  field_simp

end CatLib.Vafa
