/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Classification.Modular.PrimeData
public import CatLib.Classification.Modular.SmallRank
public import CatLib.Modular.LinearGalois
public import CatLib.Modular.VerlindeOver
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.RegularHom

@[expose] public section

/-! # Modular data on the simple classes of a complex ribbon category -/

noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "N" => categoryRule ℂ C
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "S" => r.sMatrix ℂ
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "δ" => (‖ribbonGaussSum r‖ : ℂ)

/-- Assemble the fusion laws, the character identities and balancing in
the native normalization where the vacuum has dimension one. -/
theorem premodularData : ModularData.IsPremodularData N (fusionDualClass ℂ) u S d t := by
  classical
  have h := categoryFusionSystem (C := C) ℂ
  have comm (x y z : I) : N x y z = N y x z :=
    TensorCategory.fusionCoeff_comm ℂ x.rep y.rep z.rep
  exact {
    hdual := h.dual_dual
    hN1 := fun y => by rw [h.dual_one, ite_eq_left rfl]
    hfrob := fun x y z => by
      rw [comm x y, ← h.frobenius, comm]
    hcomm := comm
    hassoc := h.assoc
    hS := sMatrix_product_factored_over ℂ r
    hsymm := sMatrix_swap r
    hone := fun x => (sMatrix_swap r x u).trans (sMatrix_vacuum_over ℂ r x)
    hSdual := fun x y => by
      rw [sMatrix_dual_left, sMatrix_dual_right, starRingEnd_self_apply]
    hd := ribbonSimpleDimension_ne_zero r
    hddual := ribbonSimpleDimension_dual r
    hd1 := ribbonDimension_vacuum_over ℂ r
    hθ := fun x y => by
      simpa only [ribbonTrace_id_eq_ribbonSimpleDimension, mul_assoc] using
        sMatrix_balancing_sum r x y
    hθdual := ribbonTwist_dual r
    hθ1 := twistScalar_vacuum_over ℂ r
    hθ0 := fun i => norm_ne_zero_iff.mp (by rw [ribbonTwist_norm_one]; exact one_ne_zero) }

/-- The same Galois permutation controls signed normalized rows and the
squares of the Galois actions on normalized twists. -/
theorem congruenceData [DecidableEq I] (hm : r.IsModular ℂ) {γ : ℂ}
    (root : γ ^ 3 = multiplicativeCentralCharge r) :
    ModularData.IsCongruenceData N (fusionDualClass ℂ) u S d t δ γ := by
  have sqD : δ ^ 2 = ∑ i : I, d i ^ 2 := gaussSum_norm_sq r hm
  have nz : δ ≠ 0 := gaussSum_norm_ne_zero r hm
  refine ⟨premodularData r, isUnit_iff_ne_zero.mpr ((r.isModular_iff_det_ne_zero ℂ).mp hm),
    sqD, ?_, ?_, ?_, ?_⟩
  · rw [root, multiplicativeCentralCharge, div_mul_cancel₀ _ nz]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro i
    exact isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i))
  · refine ⟨fun i : I => fusionFPDim ℂ i.rep, fun i =>
      one_le_fusionFPDim_of_nonzero ℂ _ (Simple.not_isZero _), ?_⟩
    intro x y
    rw [← fusionFPDim_tensor]
    exact fusionFPDim_sum_simples ℂ _
  · intro σ
    obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r hm σ
    obtain ⟨ε,sign,row⟩ := signed_rows r hm σ π move sqD nz
    refine ⟨π, ε, sign, ?_, ribbon_galois_normalized_twists r hm root σ π move⟩
    intro i j
    simpa only [div_eq_mul_inv, mul_comm δ⁻¹] using row i j

end CatLib.FusionCenter

namespace CatLib.RibbonStructure

open CategoryTheory

/-- Each prime modular category of rank two through five has a standard
fusion rule. Neither positivity of the categorical dimensions nor a
chosen labeling of simples is required. -/
theorem IsPrimeModular.isStandardRule {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {r : RibbonStructure C} (h : r.IsPrimeModular ℂ)
    (h₂ : 2 ≤ Fintype.card (SimpleClass C)) (h₅ : Fintype.card (SimpleClass C) ≤ 5) :
    ModularData.IsStandardRule (categoryRule ℂ C) := by
  classical
  obtain ⟨γ, root⟩ := IsAlgClosed.exists_pow_nat_eq (FusionCenter.multiplicativeCentralCharge r)
    (by decide : 0 < (3 : ℕ))
  obtain ⟨hm,hp⟩ := (r.isPrimeModular_iff (k := ℂ)).mp h
  exact (FusionCenter.congruenceData r hm root).isStandardRule hp h₂ h₅

end CatLib.RibbonStructure
