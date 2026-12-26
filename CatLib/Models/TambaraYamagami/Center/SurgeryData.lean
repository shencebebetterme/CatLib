/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:29:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Twist

/-! # The categorical surgery data for Tambara–Yamagami lens invariants -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open CategoryTheory Bicharacter Lens FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
local notation "Z" => Center (Category χ τ)
local notation "d" => (Real.sqrt (Fintype.card A) : ℂ)
local instance braidedFusionSurgery : BraidedFusionCategory ℂ Z := BraidedFusionCategory.ofExisting ℂ _

omit [LinearOrder A] [AddCommGroup A] in
theorem root_card_sq : (d)^2 = (Fintype.card A : ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

def delta (q : Refinements χ) : ℂ := τ⁻¹ * root (square χ τ q) / (d)

omit [LinearOrder A] in
theorem delta_sq (q : Refinements χ) : delta χ τ q ^ 2 = square χ τ q := by
  have h : (Fintype.card A : ℂ) * τ ^ 2 = 1 := IsParameterPair.card_mul_sq (χ := χ)
  rw [delta,div_pow,mul_pow,inv_pow,root_sq,root_card_sq]
  have nz := IsParameterPair.tau_ne_zero (χ := χ) (τ := τ)
  field_simp
  linear_combination -(square χ τ q) * h

variable {χ τ} {r : RibbonStructure (Center (Category χ τ))} (hr : PositiveRibbon r)
include hr

theorem dimension (l : Labels χ) :
    ribbonSimpleDimension r (label χ τ l) = (weight χ l : ℂ) := by
  rw [hr]
  exact congrArg Complex.ofReal ((fusionFPDim_iso ℂ (SimpleClass.repOfIso (obj χ τ l))).trans
    (fpDim χ τ l))

theorem other_twist (q : Refinements χ) (b : Bool) :
    (twistScalar ℂ r (label χ τ (.inr (.inr (q,b)))))⁻¹ =
      if b then delta χ τ q else -delta χ τ q := by
  have nz : (d) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity :
    (0 : ℝ) < Fintype.card A)).ne'
  apply mul_right_cancel₀ nz
  rw [defect_twist hr]
  cases b <;> simp [signed,delta,nz]

/-- The actual center realizes all data in Turaev–Vainerman §1.2,
for any choice of positive ribbon structure. -/
def surgeryData :
    CenterData χ τ (ribbonSimpleDimension r) (fun i => (twistScalar ℂ r i)⁻¹) where
  labels := labels χ τ
  delta := delta χ τ
  sq := delta_sq χ τ
  invertible a b := ⟨(dimension hr _).trans (by simp [weight]),single_twist hr a b⟩
  pair p := ⟨(dimension hr _).trans (by simp [weight]),pair_twist hr p⟩
  other q b := ⟨(congrArg (· ^ 2) (dimension hr (.inr (.inr (q,b))))).trans
    (root_card_sq (A := A)),other_twist hr q b⟩

theorem surgery_sum [Fintype (SimpleClass (Center (Category χ τ)))] (j : ℕ) :
    (∑ i, ribbonSimpleDimension r i ^ 2 * ((twistScalar ℂ r i)⁻¹) ^ j) / (2 * (Fintype.card A : ℂ))^2 =
      value χ τ j := by rw [(surgeryData hr).sum,value]

end CatLib.TambaraYamagami.Double
