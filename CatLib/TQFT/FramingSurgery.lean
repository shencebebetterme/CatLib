module

public import CatLib.TQFT.FramingScalar
public import CatLib.ModularFunctor.SurfaceInvariants

/-!
# Algebraic invariance under signed Kirby stabilization

For an isolated strand, the Kirby color is the weighted sum `Ω = ∑ᵢ dᵢ[Xᵢ]`.
A positive stabilization adds one to the signature, so the correction unit
is `D / p+`. This calculation takes an arbitrary value for the exterior link.
It does not require a construction of the linking matrix or a surgery theorem.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§4.1, and EGNO, *Tensor Categories*, §8.15.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter ModularFunctor

/-- Adding one split component of value `w` and signature contribution `s`
multiplies the normalized evaluation by `D⁻¹ w a^s`. -/
theorem ModularFunctor.surgeryScalar_add_component {k : Type*} [Field k]
    (D a : kˣ) (n : ℕ) (σ s : ℤ) (v w : k) :
    surgeryScalar D a (n+1) (σ+s) (v*w) =
      surgeryScalar D a n σ v * ((D : k)⁻¹ * w * ((a ^ s : kˣ) : k)) := by
  have shift : -((n+1 : ℕ) : ℤ) - 1 = (-(n : ℤ) - 1) + (-1) := by omega
  simp only [surgeryScalar, shift, zpow_add, zpow_neg_one, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

/-- The empty surgery diagram has value `D⁻¹` for any anomaly convention. -/
@[simp] theorem ModularFunctor.surgeryScalar_empty {k : Type*} [Field k] (D a : kˣ) :
    surgeryScalar D a 0 0 1 = (D : k)⁻¹ := by
  simp [surgeryScalar]

namespace RibbonStructure

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "K" => ∑ i : L, d i ^ 2

/-- The dimension-weighted sum `∑ᵢ dᵢ tr(θᵢ^m)` of framed unknot closures. -/
def kirbyUnknot (m : ℤ) : k :=
  ∑ i : L, d i * (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (r.framedUnknot i.rep m)

/-- Closing the Kirby color with framing `m` gives the moment `∑ᵢ θᵢ^m dᵢ²`. -/
theorem kirbyUnknot_eq_sum (m : ℤ) :
    r.kirbyUnknot k m = ∑ i : L, twistScalar k r i ^ m * d i ^ 2 := by
  unfold kirbyUnknot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [framedUnknot_rep]
  ring

@[simp] theorem kirbyUnknot_zero : r.kirbyUnknot k 0 = K := by
  simp [kirbyUnknot_eq_sum]

@[simp] theorem kirbyUnknot_one : r.kirbyUnknot k 1 = positiveGaussSum k r := by
  simp only [kirbyUnknot_eq_sum, zpow_one]
  rfl

@[simp] theorem kirbyUnknot_neg_one : r.kirbyUnknot k (-1) = negativeGaussSum k r := by
  simp only [kirbyUnknot_eq_sum, zpow_neg_one]

variable (hm : r.IsModular k)

/-- The closures with opposite unit framings satisfy `p+ p− = K`. -/
theorem kirbyUnknot_mul (hm : r.IsModular k) :
    r.kirbyUnknot k 1 * r.kirbyUnknot k (-1) = K := by
  rw [kirbyUnknot_one, kirbyUnknot_neg_one, positive_mul_negativeGaussSum k r hm]

/-- The positive Kirby unknot is nonzero because `p+ p− = K ≠ 0`. -/
theorem kirbyUnknot_one_ne_zero (hm : r.IsModular k) : r.kirbyUnknot k 1 ≠ 0 :=
  left_ne_zero_of_mul (show r.kirbyUnknot k 1 * r.kirbyUnknot k (-1) ≠ 0 by
    rw [kirbyUnknot_mul k r hm]
    exact ribbonGlobalDimension_ne_zero_over k r hm)

/-- The signature correction `a = D / p+` is a unit by modularity. -/
def surgeryCorrection (hm : r.IsModular k) (D : kˣ) : kˣ :=
  D / Units.mk0 (r.kirbyUnknot k 1) (r.kirbyUnknot_one_ne_zero k hm)

variable (D : kˣ) (hD : (D : k) ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
local notation "a" => surgeryCorrection k r hm D

include hD in
/-- The correction has the required square `a² = p− / p+`. -/
theorem surgeryCorrection_sq :
    (a : k) ^ 2 = r.kirbyUnknot k (-1) / r.kirbyUnknot k 1 := by
  have nz := r.kirbyUnknot_one_ne_zero k hm
  rw [surgeryCorrection, Units.val_div_eq_div_val, Units.val_mk0, div_pow, hD,
    ← kirbyUnknot_mul k r hm]
  field_simp

include hD in
/-- A single zero-framed Kirby component has normalized value `D⁻² K = 1`. -/
theorem surgeryScalar_zero_framed (b : kˣ) :
    surgeryScalar D b 1 0 (r.kirbyUnknot k 0) = 1 := by
  have step := surgeryScalar_add_component D b 0 0 0 1 (r.kirbyUnknot k 0)
  simp only [zero_add, one_mul, surgeryScalar_empty, zpow_zero, Units.val_one, mul_one,
    kirbyUnknot_zero, ← hD] at step
  rw [kirbyUnknot_zero, ← hD, step]
  field_simp

/-- The positive stabilization factor `D⁻¹ p+ a` is one. -/
theorem stabilization_positive : (D : k)⁻¹ * r.kirbyUnknot k 1 * (a : k) = 1 := by
  have nz := r.kirbyUnknot_one_ne_zero k hm
  rw [surgeryCorrection, Units.val_div_eq_div_val, Units.val_mk0]
  field_simp

include hD in
/-- The negative stabilization factor `D⁻¹ p− a⁻¹` is one, using `D² = p+ p−`. -/
theorem stabilization_negative : (D : k)⁻¹ * r.kirbyUnknot k (-1) * ((a⁻¹ : kˣ) : k) = 1 := by
  rw [surgeryCorrection, inv_div, Units.val_div_eq_div_val, Units.val_mk0]
  have h := (r.kirbyUnknot_mul k hm).trans hD.symm
  field_simp
  exact (mul_comm _ _).trans h

/-- Invariance of the surgery scalar when `n ↦ n+1`, `σ ↦ σ+1` and
the exterior evaluation is multiplied by the positive Kirby unknot. -/
theorem surgeryScalar_stabilize_positive (n : ℕ) (σ : ℤ) (v : k) :
    surgeryScalar D a (n+1) (σ+1) (v * r.kirbyUnknot k 1) = surgeryScalar D a n σ v := by
  rw [surgeryScalar_add_component, zpow_one, stabilization_positive, mul_one]

include hD in
/-- Invariance of the surgery scalar under the negative stabilization
`(n,σ,v) ↦ (n+1,σ−1,v p−)`. -/
theorem surgeryScalar_stabilize_negative (n : ℕ) (σ : ℤ) (v : k) :
    surgeryScalar D a (n+1) (σ-1) (v * r.kirbyUnknot k (-1)) = surgeryScalar D a n σ v := by
  rw [sub_eq_add_neg, surgeryScalar_add_component, zpow_neg_one, stabilization_negative k r hm D hD,
    mul_one]

end RibbonStructure
end CatLib
