/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:03:17 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicBlock

/-! # Verlinde positivity fixes both signs in the cubic block -/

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

namespace Frame
variable (H : Frame r)
local notation "x" => d H.b
local notation "τ" => H.σ

abbrev product := H.q 0 * H.q 1 * H.q 2

theorem q_pair : H.q 0 * H.q 1 + H.q 1 * H.q 2 + H.q 2 * H.q 0 = -3 := by
  have a := H.q_sum
  have b := H.q_sq
  rw [Fin.sum_univ_three] at a b
  linear_combination (H.q 0+H.q 1+H.q 2)/2 * a - b/2

theorem reciprocal : ∑ j, (H.q j)⁻¹ = -3 * H.product := by
  apply mul_right_cancel₀ (show H.product ≠ 0 from
    mul_ne_zero (mul_ne_zero (H.q_ne 0) (H.q_ne 1)) (H.q_ne 2))
  rw [mul_assoc,← sq,sq_eq_one_iff.mpr H.q_prod,mul_one,← H.q_pair,Fin.sum_univ_three]
  unfold product
  field_simp [H.q_ne]
  ring

abbrev mult (j : Fin 3) := fusionMultiplicity ℂ H.b.rep H.b.rep (H.B j).rep

theorem multiplicity (j : Fin 3) :
    9 * (H.mult j:ℂ) = (∑ a, H.q a ^ 2 * H.q (a+j)) - 3 * S H.b H.b * H.product := by
  have v := categorical_verlinde_over ℂ r H.modular H.b H.b (H.B j)
  rw [H.self,H.sum (fun a => S a H.b * S a H.b * S a (H.B j) / d a)] at v
  have upper (a : Fin 3) :
      S (H.A a) H.b * S (H.A a) H.b * S (H.A a) (H.B j) / d (H.A a) =
      H.q a ^ 2 * H.q (a+j) := by
    rw [H.entry_AB,H.phase_B,mul_one,H.dim_A,H.entry_A]
    change H.phase u a * H.q a * (H.phase u a * H.q a) * _ / _ = _
    rcases H.phase_sign u a with e|e <;> rw [e] <;> ring
  have lower (a : Fin 3) :
      S (H.B a) H.b * S (H.B a) H.b * S (H.B a) (H.B j) / d (H.B a) =
      S H.b H.b * (H.q a)⁻¹ := by
    rw [sMatrix_swap r _ H.b,H.first_B,H.entry_BB,H.dim_B,← sq,sq_eq_one_iff.mpr H.bottom_sign,
      one_mul,div_eq_mul_inv]
  have e : (∑ i, ribbonSimpleDimensionOver ℂ r i ^ 2) = 9 := H.dim
  simp only [upper,lower,← Finset.mul_sum,H.reciprocal,e] at v
  unfold mult
  rw [v]
  ring

theorem bottom_one : S H.b H.b = 1 := by
  have v := H.multiplicity 0
  simp only [add_zero,Fin.sum_univ_three] at v
  have sm := H.q_sum
  rw [Fin.sum_univ_three] at sm
  have e : 9*(H.mult 0:ℂ) = 3*H.product - 3 * S H.b H.b * H.product := by
    unfold product at v ⊢
    linear_combination v + (H.q 0 ^ 2 + H.q 1 ^ 2 + H.q 2 ^ 2 - (H.q 0 * H.q 1 + H.q 1 * H.q 2 + H.q 2 * H.q 0)) * sm
  refine H.bottom_sign.resolve_right fun neg => ?_
  rw [neg] at e
  rcases (show H.product = 1 ∨ H.product = -1 from H.q_prod) with p|p
  · have : 9 * H.mult 0 = 6 := by exact_mod_cast (show 9*(H.mult 0:ℂ) = 6 by rw [e,p]; ring)
    omega
  have : 9 * H.mult 0 + 6 = 0 := by
    exact_mod_cast (show 9*(H.mult 0:ℂ)+6 = 0 by rw [e,p]; ring)
  omega

theorem negative : H.product = -1 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => H.multiplicity j)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_comm] at h
  have a (i : Fin 3) : ∑ j, H.q i ^ 2 * H.q (i+j) = 0 := by
    rw [← Finset.mul_sum,show ∑ j, H.q (i+j) = ∑ j, H.q j from Equiv.sum_comp (Equiv.addLeft i) H.q,H.q_sum,mul_zero]
  refine Or.resolve_left H.q_prod fun e => ?_
  simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,H.bottom_one,show H.product = 1 from e] at h
  have eq : 9 * ∑ i, H.mult i + 9 = 0 := by
    exact_mod_cast (show 9 * (∑ i, (H.mult i:ℂ)) + 9 = 0 by linear_combination h)
  omega

end Frame
end CatLib.SmallGlobal.Cubic
