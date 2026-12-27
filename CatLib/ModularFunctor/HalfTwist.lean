/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:21:12 +08:00
-/
module

public import CatLib.ModularFunctor.TorusSurgery
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.Modular.CategoricalVerlinde

/-! # The four half-turns in Bantay's torus trace formula

Bantay, *On generalizations of Verlinde's formula*, equations (4)–(9).
Write `S` for the unnormalized Hopf links, `D = δ²` for global dimension,
`t` for the twists and `g` for the positive Gauss sum. CatLib uses the
inverse twist for the modular translation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Finset
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "D" => (∑ i : L, d i ^ 2)
local notation "g" => ribbonGaussSum r
local notation "ν" => fun i : L => secondIndicator r.toBraidingTwist.toPivotal (SimpleClass.rep i)

/-- The unnormalized vacuum column with diagonal weights `u i`. -/
def twistColumn (u : L → ℂ) (k : L) : ℂ := ∑ i : L, S k i * u i * d i

theorem twistColumn_dual (u : L → ℂ) (hu : ∀ i, u (fusionDualClass ℂ i) = u i) (k : L) :
    twistColumn r u (fusionDualClass ℂ k) = twistColumn r u k := by
  unfold twistColumn
  rw [← Equiv.sum_comp ((fusionDualClass_involutive (C := C) ℂ).toPerm _)
    (fun i : L => S k i * u i * d i)]
  apply sum_congr rfl
  intro i _
  change _ = S k (fusionDualClass ℂ i) * u (fusionDualClass ℂ i) * d (fusionDualClass ℂ i)
  rw [hu, ribbonSimpleDimension_dual, sMatrix_dual_right, sMatrix_dual_left]

local notation "A" => twistColumn r (fun i => t i ^ 2)
local notation "B" => twistColumn r (fun i => (t i)⁻¹ ^ 2)

/-- Move one twist through the two Hopf links using the cubic relation.
This gives the relative phase of the two vacuum columns. -/
theorem twistColumn_phase (k : L) : g * B k = conj g * t k * A k := by
  have step (i : L) : t i * (∑ j : L, S i j * t j * d j) = g * d i := by
    simpa only [ribbonTrace_id_eq_ribbonSimpleDimension] using! sMatrix_twist_dimension_sum r i
  have nz (i : L) : t i ≠ 0 := by
    intro h
    have := ribbonTwist_norm_one r i
    simp [h] at this
  unfold twistColumn
  rw [mul_sum, mul_sum]
  calc
    _ = ∑ i : L, ∑ j : L, (S k i * (t i)⁻¹ * S i j) * (t j * d j) := by
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = S k i * (t i)⁻¹ ^ 2 * (g * d i) := by ring
        _ = _ := by
          rw [← step i, mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          field_simp [nz]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, sMatrix_inverseTwist_sMatrix]
      ring

include hm
/-- Transform the second indicators by a Hopf-link row. The product
of the two opposite twist columns equals `D * d k * ∑ a, S k a * ν a`. -/
theorem indicator_twistColumn (k : L) :
    A k * B k = D * d k * ∑ a : L, S k a * ν a := by
  unfold twistColumn
  calc
    _ = ∑ i : L, ∑ j : L, ∑ a : L,
          S k a * d k * ((fusionMultiplicity ℂ i.rep j.rep a.rep : ℂ) *
            (t i / t j) ^ 2 * (d i * d j)) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = (S i k * S k j) * ((t i / t j)^2 * (d i * d j)) := by
          rw [sMatrix_swap r i k, div_eq_mul_inv]; ring
        _ = _ := by
          rw [sMatrix_product, sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [sMatrix_swap r a k]
          ring
    _ = _ := by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have h := modular_secondIndicator r hm a
      unfold ribbonIndicatorNumerator ModularData.bantaySum at h
      change D * ν a = _ at h
      simp_rw [← mul_sum]
      rw [← h]
      ring

/-- Orthogonality paired with any two vectors. The second transform
uses the row of the dual object, so the pairing is bilinear. -/
theorem sMatrix_bilinear_sum (x y : L → ℂ) :
    (∑ k : L, (∑ a : L, S k a * x a) * (∑ b : L, S (fusionDualClass ℂ k) b * y b)) =
      D * ∑ a : L, x a * y a := by
  conv_lhs => arg 2; ext k; rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ b : L, (∑ k : L, S a k * S (fusionDualClass ℂ b) k) * (x a * y b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [sMatrix_swap r a k, sMatrix_dual_left, sMatrix_dual_left, sMatrix_swap r b k]
      ring
    _ = _ := by simp [sMatrix_orthogonality r hm, ite_mul]

/-- The transform of the second indicators is invariant under duality. -/
theorem indicator_transform_dual (k : L) :
    (∑ a : L, S (fusionDualClass ℂ k) a * ν a) = ∑ a : L, S k a * ν a := by
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero _ r.isSpherical
  apply mul_left_cancel₀ (mul_ne_zero nz (ribbonSimpleDimension_ne_zero r k))
  have h := indicator_twistColumn r hm (fusionDualClass ℂ k)
  rw [twistColumn_dual _ _ (fun i => by rw [ribbonTwist_dual]),
    twistColumn_dual _ _ (fun i => by rw [ribbonTwist_dual]),
    ribbonSimpleDimension_dual] at h
  exact h.symm.trans (indicator_twistColumn r hm k)

omit hm in
/-- Vacuum column of `Λ(1/2) = T^(-1/2) S⁻¹ T⁻² S T^(-1/2)`.
Here `T i = ζ / t i`, `u i` is an inverse square root of `T i` and
`S⁻¹` uses the dual row. The vacuum entry of the normalized S-column
at `i` is `d i / δ`. -/
def halfLambdaVacuum (δ ζ : ℂ) (u : L → ℂ) (k : L) : ℂ :=
  u k * (∑ i : L, S (fusionDualClass ℂ k) i / δ *
    ((ζ / t i)⁻¹ ^ 2) * (d i / δ)) * u (fusionUnitClass ℂ)

/-- The half-turn phase cancels after squaring. The result is independent
of every choice of the square roots and of the anomaly cube root. -/
theorem halfLambdaVacuum_sq {δ ζ : ℂ} (hδ : δ ^ 2 = D) (hζ : ζ ^ 3 = g / δ)
    (u : L → ℂ) (hu : ∀ i, u i ^ 2 = t i / ζ) (k : L) :
    halfLambdaVacuum r δ ζ u k ^ 2 = d k / D * ∑ a : L, S k a * ν a := by
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero _ r.isSpherical
  have dn : δ ≠ 0 := fun e => nz (by rw [← hδ, e]; norm_num)
  have gg := gaussSum_mul_conj r hm
  have gn : g ≠ 0 := left_ne_zero_of_mul (gg ▸ nz : g * conj g ≠ 0)
  have zn : ζ ≠ 0 := fun e => (div_ne_zero gn dn) (by rw [← hζ, e]; norm_num)
  have col : halfLambdaVacuum r δ ζ u k =
      u k * (A k / (D * ζ ^ 2)) * u (fusionUnitClass ℂ) := by
    rw [halfLambdaVacuum, ← twistColumn_dual r (fun i => t i ^ 2)
      (fun i => by rw [ribbonTwist_dual]) k, twistColumn, sum_div]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [inv_div, ← hδ]
    field_simp
  rw [col, mul_pow, mul_pow, hu, hu, twistScalar_vacuum_over]
  calc
    _ = t k * A k ^ 2 / (D ^ 2 * (ζ ^ 3) ^ 2) := by ring
    _ = A k * B k / D ^ 2 := by
      rw [hζ, div_pow, hδ]
      have eq : g ^ 2 * B k = D * (t k * A k) := by
        rw [sq, mul_assoc, twistColumn_phase, ← gg]; ring
      field_simp
      simp only [inv_eq_one_div, div_pow, one_pow] at eq
      linear_combination -A k * eq
    _ = _ := by rw [indicator_twistColumn r hm]; field_simp

omit hm in
/-- Genus-zero twisted dimension with four vacuum insertions of
characteristic `1/2`, namely `∑ k, S₀ₖ² * (Λₖ₀(1/2) / S₀ₖ)⁴`
with the normalized `S₀ₖ = d k / δ`. -/
def fourHalfTwistedDimension (δ ζ : ℂ) (u : L → ℂ) : ℂ :=
  ∑ k : L, (d k / δ) ^ 2 * (halfLambdaVacuum r δ ζ u k / (d k / δ)) ^ 4

/-- Bantay, equation (9). The elliptic involution has four fixed points
with local rotation by a half-turn. The trace of the normalized action is the associated
twisted dimension for every choice of compatible roots. -/
theorem torus_involution_twisted_dimension {δ ζ : ℂ} (hδ : δ ^ 2 = D)
    (hζ : ζ ^ 3 = g / δ) (u : L → ℂ) (hu : ∀ i, u i ^ 2 = t i / ζ) :
    Matrix.trace ((δ⁻¹ • S) ^ 2) = fourHalfTwistedDimension r δ ζ u := by
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero _ r.isSpherical
  have dn : δ ≠ 0 := fun e => nz (by rw [← hδ, e]; norm_num)
  rw [torus_involution_trace r hm hδ, fourHalfTwistedDimension]
  apply mul_left_cancel₀ nz
  have e := sMatrix_bilinear_sum r hm (ν) (ν)
  simp only [← sq] at e
  rw [← e, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [indicator_transform_dual r hm, div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    div_pow (halfLambdaVacuum r δ ζ u k),
    halfLambdaVacuum_sq r hm hδ hζ u hu, div_pow (d k), hδ]
  have dk := ribbonSimpleDimension_ne_zero r k
  field_simp

/-- Equation (9) without any roots supplied. The twisted dimension
equals the indicator sum for compatible choices of all three roots. -/
theorem exists_fourHalfTwistedDimension :
    ∃ (δ ζ : ℂ) (u : L → ℂ), δ ^ 2 = D ∧ ζ ^ 3 = g / δ ∧
      (∀ i, u i ^ 2 = t i / ζ) ∧
      fourHalfTwistedDimension r δ ζ u = ∑ a : L, ν a ^ 2 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (D) (show 0 < (2 : ℕ) by decide)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (g / δ) (show 0 < (3 : ℕ) by decide)
  choose u hu using fun i : L =>
    IsAlgClosed.exists_pow_nat_eq (t i / ζ) (show 0 < (2 : ℕ) by decide)
  exact ⟨δ, ζ, u, hδ, hζ, hu, (torus_involution_twisted_dimension r hm hδ hζ u hu).symm.trans
    (torus_involution_trace r hm hδ)⟩

end CatLib.FusionCenter
