/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:14:45 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Fourier
public import CatLib.Classification.RankFive.PerfectQuartic.Products
public import CatLib.Classification.RankFive.PerfectQuartic.Norm
public import CatLib.Classification.RankFive.PerfectDimensions

/-! # Exclusion using the normalized quartic orbit

For each reciprocal codegree `qᵢ` use the root `1 / (f qᵢ)`. The
pairing obstruction is applied in these coordinates, so the ordinary
Fourier inequalities scale by `f²`, and the norm by `f⁴`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

namespace PerfectQuartic
open FusionCenter
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "σ" => dimensionFieldLift C

local notation "X" => perronReciprocal C
set_option quotPrecheck false
local notation "Xr" => (fun g : dimensionField C ≃ₐ[ℚ] dimensionField C =>
  (g (perronReciprocal C) : ℂ).re)

namespace RationalRow
variable (r : RationalRow C)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

local notation "Y" => indicatorPerron p hs hp
local notation "Q" => ∑ g : dimensionField C ≃ₐ[ℚ] dimensionField C,
  (g (indicatorPerron p hs hp) : ℂ).re

open QuarticFourier QuarticTrace

private theorem scale_product {f : ℕ} (fp : 0 < f) (q : Fin 4 → ℝ)
    (pos : ∀ i, 0 < q i)
    (bound : 1 ≤ (Search.cap f : ℝ)*(q 0*q 1*q 2*q 3)) :
    let x (i) := ((f : ℝ)*q i)⁻¹
    x 0*x 1*x 2*x 3*(f:ℝ)^4 ≤ Search.cap f := by
  intro x
  have a := pos 0
  have b := pos 1
  have c := pos 2
  have d' := pos 3
  apply le_of_mul_le_mul_right _ (show 0 < q 0*q 1*q 2*q 3 by positivity)
  apply le_trans _ bound
  dsimp only [x]
  field_simp
  exact le_rfl

include r in
theorem impossible (pu : IsPseudoUnitary C) (perfect : Subsingleton (Skeleton C)ˣ) :
    False := by
  have size : Nat.card G = 4 := (Nat.card_eq_fintype_card.trans r.card)
  obtain ⟨cyclic, w, base, law⟩ := numbered_group size
  let q : Fin 4 → ℝ := Xr ∘ w
  let x := r.root ∘ w
  obtain ⟨p, hs, hp⟩ := pu.existsUnique_positivePivot.exists
  obtain ⟨all, cyc, joint⟩ := r.fourier_bounds p hs hp w base law
  obtain ⟨q₄, q₅, qlo⟩ := r.indicator_bounds p hs hp
  have mass : ∑ i, q i = 1 - (r.f:ℝ)⁻¹ := (w.sum_comp Xr).trans r.sum_mass
  have hi : q 0 ≤ 1/17 := by
    have large := perfect_large r.rank perfect (by have := r.deg; omega)
    simp only [q, Function.comp_apply, base]
    change (perronReciprocal C : ℂ).re ≤ _
    rw [perronReciprocal_re, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) large.le
  have basic (i : Fin 4) (ne : i ≠ 0) :
      5*(2*(q 0+q i)-(1-(r.f:ℝ)⁻¹))^2 ≤ 1 := by
    rw [← mass]
    exact all i ne
  have sum := mass
  rw [Fin.sum_univ_four] at sum
  have norm := norm_lower r.four (basic 1 (by decide)) (basic 2 (by decide))
    (basic 3 (by decide)) sum hi rfl joint q₄ q₅ qlo
  have prod := scale_product r.fpos q (fun i => perronReciprocal_orbit_pos C (w i)) norm
  have inv (i) : (x i)⁻¹ = (r.f:ℝ)*q i := inv_inv _
  have c₂ : contrast (x 0) (x 1) (x 2) (x 3) = (r.f:ℝ)*coeff q 2 := by
    simp only [contrast, inv, coeff, Fin.sum_univ_four]
    ring
  have c₁ : contrast (x 0) (x 2) (x 1) (x 3) = (r.f:ℝ)*coeff q 1 := by
    simp only [contrast, inv, coeff, Fin.sum_univ_four]
    ring
  have c₃ : contrast (x 0) (x 1) (x 3) (x 2) = (r.f:ℝ)*coeff q 3 := by
    simp only [contrast, inv, coeff, Fin.sum_univ_four]
    ring
  have sq (i : Fin 4) (ne : i ≠ 0) : 5*((r.f:ℝ)*coeff q i)^2 ≤ (r.f:ℝ)^2 := by
    have b : 5*coeff q i ^ 2 ≤ 1 := all i ne
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (r.f:ℝ))]
  refine r.exclude pu w law ?_ prod ?_ ?_ ?_ ?_
  · rw [inv, inv, inv, inv, ← mul_add, ← mul_add, ← mul_add, sum,
      Nat.cast_sub r.fpos, Nat.cast_one]
    have nz : (r.f:ℝ) ≠ 0 := by exact_mod_cast r.fpos.ne'
    rw [mul_sub, mul_one, mul_inv_cancel₀ nz]
  · rw [c₂]; exact sq _ (by decide)
  · rw [c₁]; exact sq _ (by decide)
  · rw [c₃]; exact sq _ (by decide)
  · intro h
    rw [c₁, c₃]
    have b : 15*(coeff q 1 ^ 2 + coeff q 3 ^ 2) ≤ 2 := cyc h
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (r.f:ℝ))]

end RationalRow
end PerfectQuartic
end CatLib.RankFive
