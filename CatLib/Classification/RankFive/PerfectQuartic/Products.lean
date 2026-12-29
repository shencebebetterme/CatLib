/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:59:22 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Pairings
public import CatLib.Classification.RankFive.PerfectQuartic.Roots
public import CatLib.Classification.RankFive.QuarticTrace.Numbering

/-! # The integral pairing obstruction

The product of the normalized roots is congruent to 256. The squares
of two pairings divided by the product are Laurent polynomials in
ratios of roots. They are rational algebraic integers, congruent to 4
and 16 respectively. This uses the order itself and requires no
assumption that it is integrally closed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuartic
open CategoryTheory QuarticFourier QuarticTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RationalRow C} {a b c d : ℝ}

/-- A positive fixed expression in the order is an ordinary natural number. -/
private theorem natural {j : ℤ} (h : r.order.Represents j a) (pos : 0 < a)
    (fixed : Fixed a) : ∃ n : ℕ, (n : ℝ) = a := by
  obtain ⟨n, _, e⟩ := nat_of_fixed_real pos h.integral fixed
  exact ⟨n, e.symm⟩

private theorem natural_residue {j : ℕ} (h : r.order.Represents j a) (pos : 0 < a)
    (fixed : Fixed a) : ∃ n : ℕ, (n : ℝ) = a ∧ n % r.f = j % r.f := by
  obtain ⟨n, _, e, res⟩ := h.natural pos fixed
  exact ⟨n, e.symm, res⟩

private theorem pairing_residue (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ab : r.order.Represents 1 ((a : ℂ)/b)) (cd : r.order.Represents 1 ((c : ℂ)/d))
    (ba : r.order.Represents 1 ((b : ℂ)/a)) (dc : r.order.Represents 1 ((d : ℂ)/c)) :
    r.order.Represents (↑(4 : ℕ)) (↑((a*c+b*d)^2 / (a*b*c*d)) : ℂ) := by
  have t := ((ab.mul cd).add (ba.mul dc)).add (CharacterOrder.Represents.of_int r.order 2)
  norm_num at t
  convert t using 1
  norm_cast
  field_simp
  ring

private theorem cross_residue (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ac : r.order.Represents 1 ((a : ℂ)/c)) (ca : r.order.Represents 1 ((c : ℂ)/a))
    (bd : r.order.Represents 1 ((b : ℂ)/d)) (db : r.order.Represents 1 ((d : ℂ)/b)) :
    r.order.Represents (↑(16 : ℕ)) (↑(((a+c)*(b+d))^2 / (a*b*c*d)) : ℂ) := by
  have t := ((ac.add ca).add (CharacterOrder.Represents.of_int r.order 2)).mul
    ((bd.add db).add (CharacterOrder.Represents.of_int r.order 2))
  norm_num at t
  convert t using 1
  norm_cast
  field_simp
  ring

open IntrinsicSphericalization
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)

theorem RationalRow.numbered (r : RationalRow C) {cyclic : Bool} {w : Fin 4 ≃ G}
    (law : ∀ i j, w (quarticMul cyclic i j) = w i * w j) :
    Numbered cyclic (r.root ∘ w) := by
  let := dimensionField_finite C
  let := dimensionField_isAbelianGalois C
  intro τ
  refine ⟨w.symm (AlgEquiv.restrictNormalHom (dimensionField C) τ), fun j => ?_⟩
  rw [Function.comp_apply, r.root_galois, Function.comp_apply, law, w.apply_symm_apply]

/-- The pairing obstruction applies to a numbered orbit of the normalized
global dimension once the norm and the ordinary Fourier estimates are known. -/
theorem RationalRow.exclude (r : RationalRow C) (pu : IsPseudoUnitary C)
    {cyclic : Bool} (w : Fin 4 ≃ G) (law : ∀ i j, w (quarticMul cyclic i j) = w i * w j) :
    let x := r.root ∘ w
    (↑(r.f-1 : ℕ) : ℝ) = (x 0)⁻¹+(x 1)⁻¹+(x 2)⁻¹+(x 3)⁻¹ →
    x 0*x 1*x 2*x 3*(r.f : ℝ)^4 ≤ (Search.cap r.f : ℝ) →
    5 * contrast (x 0) (x 1) (x 2) (x 3) ^ 2 ≤ (r.f : ℝ)^2 →
    5 * contrast (x 0) (x 2) (x 1) (x 3) ^ 2 ≤ (r.f : ℝ)^2 →
    5 * contrast (x 0) (x 1) (x 3) (x 2) ^ 2 ≤ (r.f : ℝ)^2 →
    (cyclic = true → 15 * (contrast (x 0) (x 2) (x 1) (x 3) ^ 2 +
      contrast (x 0) (x 1) (x 3) (x 2) ^ 2) ≤ 2*(r.f : ℝ)^2) → False := by
  intro x sum norm i₂ i₁ i₃ strong
  have hx : Numbered cyclic x := r.numbered law
  have inj : Function.Injective x := r.root_injective.comp w.injective
  have pos (i : Fin 4) : 0 < x i := r.root_pos _
  have a := pos 0
  have b := pos 1
  have c := pos 2
  have d := pos 3
  have rep (i : Fin 4) : r.order.Represents (-4) (x i) := r.root_residue pu _
  have ratio (i j : Fin 4) : r.order.Represents 1 ((x i : ℂ)/x j) := r.ratio_residue pu _ _
  have ⟨fm, ft, fj, fv⟩ := hx.fixed
  obtain ⟨m, hm, mr⟩ := natural_residue (r := r) (j := 256)
    (by rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
        exact (((rep 0).mul (rep 1)).mul (rep 2)).mul (rep 3))
    (by positivity) fm
  obtain ⟨A, ht⟩ := natural (r := r) (j := -16)
    (by rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add]
        exact (((rep 0).add (rep 1)).add (rep 2)).add (rep 3)) (by positivity) ft
  obtain ⟨J, hj⟩ := natural (r := r) (j := 32)
    (by simp only [Complex.ofReal_add, Complex.ofReal_mul]
        exact ((rep 0).mul (rep 2)).add ((rep 1).mul (rep 3))) (by positivity) fj
  obtain ⟨v, hv⟩ := natural (r := r) (j := 64)
    (by simp only [Complex.ofReal_add, Complex.ofReal_mul]
        exact ((rep 0).add (rep 2)).mul ((rep 1).add (rep 3))) (by positivity) fv
  obtain ⟨p, hp, pr⟩ := natural_residue
    (pairing_residue a b c d (ratio 0 1) (ratio 2 3) (ratio 1 0) (ratio 3 2))
    (by positivity) (fj.sq_div fm)
  obtain ⟨q, hq, qr⟩ := natural_residue
    (cross_residue a b c d (ratio 0 2) (ratio 2 0) (ratio 1 3) (ratio 3 1))
    (by positivity) (fv.sq_div fm)
  rw [← hm] at norm
  refine pairings_impossible a b c d (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    r.four sum hm (by exact_mod_cast norm) ht hj hv ?_ ?_ mr pr qr i₂ i₁ i₃ ?_
  · rw [hm, hj, hp, mul_div_cancel₀ _ (by positivity)]
  · rw [hm, hv, hq, mul_div_cancel₀ _ (by positivity)]
  cases cyclic
  · left
    obtain ⟨P, ep⟩ := natural (r := r) (j := 32)
      (by simp only [Complex.ofReal_add, Complex.ofReal_mul]
          exact ((rep 0).mul (rep 1)).add ((rep 2).mul (rep 3))) (by positivity) hx.klein.1
    obtain ⟨Q, eq⟩ := natural (r := r) (j := 32)
      (by simp only [Complex.ofReal_add, Complex.ofReal_mul]
          exact ((rep 0).mul (rep 3)).add ((rep 1).mul (rep 2))) (by positivity) hx.klein.2
    exact ⟨P, Q, ep, eq⟩
  · exact .inr (strong rfl)

end CatLib.RankFive.PerfectQuartic
