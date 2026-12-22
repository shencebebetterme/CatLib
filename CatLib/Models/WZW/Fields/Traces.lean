/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:26:36 +08:00
-/
module

public import CatLib.Models.WZW.Fields.RealCyclotomic
public import CatLib.Models.SlTwo.Fields.Square
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts

/-! # Finite sums of reciprocal pairs and fields of shifted quantum integers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Real MonoidalCategory Limits

theorem cos_trace (m i : ℕ) :
    zeta (2*m) ^ i + (zeta (2*m) ^ i)⁻¹ = ((2*cos (i*(π/m)) : ℝ) : ℂ) := by
  rw [zeta,← Complex.exp_nat_mul,← Complex.exp_neg,Complex.ofReal_mul,
    Complex.ofReal_cos,Complex.cos]
  push_cast
  rw [show (i : ℂ) * (2*π*Complex.I/(2*m)) = i*(π/m)*Complex.I by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  ring

theorem sum_traces (m n r : ℕ) :
    (∑ i : Fin n, (zeta (2*m)^(2*i.val+r)+(zeta (2*m)^(2*i.val+r))⁻¹)) *
      (sin (π/m) : ℂ) =
      ((sin ((2*(n : ℝ)+r-1)*(π/m)) - sin (((r : ℝ)-1)*(π/m)) : ℝ) : ℂ) := by
  simp only [cos_trace,← Complex.ofReal_sum,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  induction n with
  | zero => simp
  | succ n ih =>
    let x := π/m
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [add_mul,ih]
    push_cast
    rw [show 2*((n : ℝ)+1)+r-1 = 2*n+r+1 by ring,add_mul (2*(n:ℝ)+r) 1,
      sub_mul (2*(n:ℝ)+r) 1,one_mul,sin_add,sin_sub]
    ring

theorem shifted_square {k : ℕ} (a : SlTwo.Weight k) (K : IntermediateField ℚ ℂ)
    (h : ((SlTwo.qdim k a : ℂ) + 1)^2 ∈ K) : (SlTwo.qdim k a : ℂ) ∈ K := by
  let := SimpleClass.fintype ℂ (SlTwo.SU2 k)
  let X := SlTwo.SU2.line k a
  let I := 𝟙_ (SlTwo.SU2 k)
  let : HasFiniteBiproducts (SlTwo.SU2 k) := Abelian.hasFiniteBiproducts
  let Y := X ⊞ I
  let D := dimensionSubcategory (C := SlTwo.SU2 k) ℂ K
  have e : fusionFPDim ℂ Y = SlTwo.qdim k a + 1 := by
    have t := fusionFPDim_bicone ℂ (BinaryBiproduct.bicone X I) biprod.total
    rw [show fusionFPDim ℂ X = SlTwo.qdim k a from SlTwo.SU2.line_fpDim k a,
      show fusionFPDim ℂ I = 1 from fusionFPDim_unit ℂ] at t
    exact t
  have p : D.property (Y ⊗ Y) := by
    rw [show D = dimensionSubcategory (C := SlTwo.SU2 k) ℂ K from rfl,
      dimensionSubcategory_iff,fusionFPDim_tensor,e,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_one,← sq]
    exact h
  let i : X ⟶ Y := biprod.inl
  let j : I ⟶ Y := biprod.inr
  let := MultiringCategory.mono_tensorHom ℂ i j
  have g := (dimensionSubcategory_iff ℂ K _).mp (D.property.prop_of_mono (i ⊗ₘ j) p)
  rw [fusionFPDim_tensor,show fusionFPDim ℂ I = 1 from fusionFPDim_unit ℂ,
    mul_one,SlTwo.SU2.line_fpDim] at g
  exact g

end CatLib.WZW
