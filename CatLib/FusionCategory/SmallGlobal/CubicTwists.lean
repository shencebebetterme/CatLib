/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:09:13 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicFusion

/-! # Balancing and the order-three ratio of consecutive twists -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Table
variable (T : Table r)
local notation "a" => T.A
local notation "b" => T.B
local notation "q" => T.q
local notation "t" => twistScalar ℂ r
local notation "U" => t (T.A 1)
local notation "V" => t (T.A 2)
local notation "z" => (fun i => t (T.B i))

theorem balance_square (i : Fin 3) : z i ^ 2 = 1 + V + z (i+1) * q (i+1) := by
  have h := sMatrix_balancing_sum r (b i) (b i)
  simp only [T.bb,mul_one,ribbonTrace_id_eq_ribbonSimpleDimension,mul_assoc] at h
  have e := T.square i fun j => t j * d j
  rw [twistScalar_vacuum,Frame.unit_dim,T.da,T.db,show sign 2 = 1 from rfl,mul_one,mul_one] at e
  exact (pow_two _).trans (h.trans e)

theorem balance_pair (i : Fin 3) : z i * z (i+1) = -U + z i * q i := by
  have h := sMatrix_balancing_sum r (b i) (b (i+1))
  simp only [T.bb,mul_one,ribbonTrace_id_eq_ribbonSimpleDimension,mul_assoc] at h
  have e := T.pair i fun j => t j * d j
  rw [T.da,T.db,show sign 1 = -1 from rfl,mul_neg_one] at e
  exact h.trans e

theorem twist_unit (i : L) : t i * conj (t i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ribbonTwist_norm_one]
  simp

theorem twist_ne (i : L) : t i ≠ 0 := left_ne_zero_of_mul_eq_one (twist_unit i)

theorem real_part (i : Fin 3) : q i = z (i+1) + conj (z (i+1)) := by
  have e : U = z i * (q i - z (i+1)) := by linear_combination T.balance_pair i
  have sq := twist_unit (r:=r) (a 1)
  have re : conj (q i) = q i := by rw [← T.db,ribbonSimpleDimension_real]
  rw [e,map_mul,map_sub,re,mul_mul_mul_comm,twist_unit,one_mul] at sq
  apply mul_left_cancel₀ (show q i ≠ 0 by rw [← T.db]; exact ribbonSimpleDimension_ne_zero _ _)
  linear_combination sq - twist_unit (r:=r) (b (i+1))

theorem ratio (i : Fin 3) : U * z (i+1) = z i := by
  have e := T.balance_pair i
  rw [T.real_part] at e
  linear_combination z (i+1) * e + z i * twist_unit (r:=r) (b (i+1))

theorem ratio_cube : U ^ 3 = 1 := by
  apply mul_right_cancel₀ (twist_ne (r:=r) (b 0))
  rw [one_mul]
  have e : U * z 0 = z 2 := T.ratio 2
  have h : U * z 2 = z 1 := T.ratio 1
  have l : U * z 1 = z 0 := T.ratio 0
  linear_combination U^2 * e + U*h + l

end Table
end CatLib.SmallGlobal.Cubic
