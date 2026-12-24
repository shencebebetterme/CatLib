/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:34:01 +08:00
-/
module

public import CatLib.Modular.IntegralGaussIndex
public import CatLib.Modular.SecondGaussNorm
public import CatLib.FusionCategory.Indicators.Exponent

/-! # Galois symmetry of the regular indicators of a modular category

Ng–Schopieray–Wang, Proposition 3.3 and Theorem 4.1, equation (4.11).
Multiply the formulas for opposite indices before applying the field
automorphism. This avoids a commutativity assumption on complex conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
  [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r
local notation "g" => integerGaussSum r
local notation "P" => r.toBraidingTwist.toPivotal

/-- At positive indices use the dimension-weighted rotation traces.
At negative indices use conjugation, and at zero the global dimension. -/
def signedRegularIndicator {A : Type*} [Category* A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] (p : PivotalStructure A) : ℤ → ℂ
  | .ofNat 0 => ∑ i : SimpleClass A, pivotalDimension ℂ p i.rep ^ 2
  | .ofNat (m+1) => regularIndicator p m
  | .negSucc m => conj (regularIndicator p m)

abbrev modularIndicator : ℤ → ℂ := signedRegularIndicator (P)

include hm

theorem higherGaussSum_indicator (m : ℕ) :
    higherGaussSum r (m+1) * conj (higherGaussSum r (m+1)) =
      D * regularIndicator (P) m := by
  let := fusionCategory_center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  rw [higherGaussSum_mul_conj r hm]
  exact higherGaussSum_center (P) r.isSpherical m

theorem integerGaussSum_indicator (a : ℤ) :
    g a * g (-a) = D * modularIndicator r a := by
  match a with
  | .ofNat 0 =>
    change g 0 * g (-0) = D * D
    simp [integerGaussSum]
  | .ofNat (m+1) =>
    change g (↑(m+1 : ℕ)) * g (-↑(m+1 : ℕ)) = D * regularIndicator (P) m
    rw [integerGaussSum_neg,integerGaussSum_natCast,higherGaussSum_indicator r hm]
  | .negSucc m =>
    change g (-↑(m+1 : ℕ)) * g (- -↑(m+1 : ℕ)) = D * conj (regularIndicator (P) m)
    rw [neg_neg,integerGaussSum_neg,integerGaussSum_natCast]
    have h := congrArg (starRingEnd ℂ) (higherGaussSum_indicator r hm m)
    simpa only [map_mul,map_sum,map_pow,ribbonSimpleDimension_real,starRingEnd_self_apply] using h

/-- Equation (4.11), including zero and negative indices. -/
theorem modularIndicator_galois (σ : ℂ ≃+* ℂ) (n : ℤ)
    (inv : ∀ i : L, σ (t i) ^ n = t i) (a : ℤ) :
    modularIndicator r (a*n) = σ (modularIndicator r a) * (D / σ D) := by
  obtain ⟨π,_,h⟩ := integerGaussSum_galois r hm σ n inv
  have nz : D ≠ 0 := ribbonGlobalDimension_ne_zero_over ℂ r hm
  have snz := (map_ne_zero σ).mpr nz
  have tn : t (π (fusionUnitClass ℂ)) ≠ 0 := (Vafa.twistUnit ℂ r (π (fusionUnitClass ℂ))).ne_zero
  apply mul_left_cancel₀ nz
  rw [← integerGaussSum_indicator r hm,← neg_mul,h a,h (-a),neg_mul,zpow_neg]
  rw [← mul_assoc, mul_right_comm _ _ (σ _ * _),mul_assoc _ _ (_⁻¹),
    mul_inv_cancel₀ (zpow_ne_zero _ tn),mul_one,mul_mul_mul_comm,
    ← map_mul,integerGaussSum_indicator r hm,map_mul]
  field_simp

end CatLib.FusionCenter
