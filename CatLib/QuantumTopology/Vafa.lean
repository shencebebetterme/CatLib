/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:20:03 +08:00
-/
module

public import CatLib.QuantumTopology.GaussSums
public import CatLib.QuantumTopology.GlobalDimension
public import CatLib.Modular.SplitCriterion
import Canon.TensorCat.AndersonMooreVafa.Proofs

/-! # The Anderson–Moore–Vafa bounds (R567)

An arbitrary square root works for both bounds. Nondegeneracy is needed
only for the assertion about the normalized positive Gauss sum.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "D" => ∑ i : I, ribbonSimpleDimensionOver k r i ^ 2

theorem andersonMooreVafa {z : k} (hz : z ^ 2 = D) :
    (D ≠ 0 ∧ IsAlgebraic ℚ D) ∧
      (∀ i : I, IsOfFinOrder (twistScalar k r i) ∧
        IsIntegral ℤ (z ^ 5 / (orderOf (twistScalar k r i) : k))) ∧
      (r.IsModular k →
        IsOfFinOrder (positiveGaussSum k r / z) ∧
          IsIntegral ℤ (4 * (Fintype.card I : k) * z ^ 5 /
            (orderOf (positiveGaussSum k r / z) : k))) := by
  let := BraidedFusionCategory.ofExisting k C
  let := isFusion k C
  let := Fintype.ofEquiv _ (labels C)
  have d := (globalDim k C).trans (r.intrinsicDim_eq_sum k)
  have h := TensorCat.anderson_moore_vafa_proved r.θ (premodular k r) z (hz.trans d.symm)
  have e : TensorCat.globalDim k C ^ 2 * z = z ^ 5 := by rw [d, ← hz]; ring
  refine ⟨d ▸ h.1, ?_, ?_⟩
  · intro i
    have t := h.2.1 (labels C i)
    rwa [twist, e] at t
  · intro hm
    have g := (h.2.2 ((modularCriterion k r).mpr hm)).2
    rw [gaussSum_one, e, ← Fintype.card_congr (labels C),
      mul_right_comm (4 : k)] at g
    exact g

end CatLib.QuantumTopology
