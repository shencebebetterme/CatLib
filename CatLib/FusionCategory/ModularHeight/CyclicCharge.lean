/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:49:39 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicChargePointed
public import CatLib.FusionCategory.ModularHeight.IsingPairMetric

/-! # Recognition of the negative cyclic category by dimension and charge -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter PointedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {X : Witt.Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}

/-- A positive modular category of dimension four and central charge
exp(−πi/4) is braided equivalent to the explicit cyclic model. -/
theorem cyclic_of_charge (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r = (Ising.ζ ^ 2)⁻¹)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    Nonempty (LinearBraidedEquivalence ℂ X.C (CyclicMetric.Ambient 1)) := by
  have pt := pointed_of_negative_eighth (X := X) hr h dim
  let := FusionCategory.simpleUnit (C := X.C) ℂ
  have card : Nat.card (Skeleton X.C)ˣ = 4 := by
    rw [← Nat.card_congr (simpleClassEquivTensorUnits pt), Nat.card_eq_fintype_card]
    exact_mod_cast (((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans dim)
  have eighth (i : SimpleClass X.C) : twistScalar ℂ r i ^ 8 = 1 := by
    apply Witt.twist_eighth_of_fourth hr i (pt _ inferInstance)
    have power := pow_card_eq_one' (x := simpleClassEquivTensorUnits pt i)
    rw [card, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at power
    exact power
  have z : (Ising.ζ ^ 2)⁻¹ ^ 8 = 1 := by
    rw [inv_pow,← pow_mul, show 2 * 8 = 16 from rfl, Ising.ζ_primitive.pow_eq_one,inv_one]
  have a := charge_gauss (X := X) hr h dim
  have d (i : SimpleClass X.C) : ribbonSimpleDimension r i = 1 := by
    rw [hr i, fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance), Complex.ofReal_one]
  simp only [d,one_pow,mul_one] at a
  obtain ⟨i,hi⟩ := eighth_sum_occurs _ _ z eighth a
  let x := i.rep
  let inv := pt x (by dsimp [x]; infer_instance)
  let u := ((isTensorInvertible_iff_isUnit x).mp inv).unit
  let := (inv.tensor inv).simple
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  let := finiteUnits ℂ X.C
  let e : x ≅ PointedBraiding.rep u := (fromSkeletonToSkeletonIso _).symm
  have q : ((fusionForm ℂ X.C).q u : ℂ) = (Ising.ζ ^ 2)⁻¹ := by
    rw [← hi]
    exact smul_left_injective ℂ (id_nonzero (x ⊗ x))
      ((self_spec_of_iso (hasScalarEnd_unit ℂ (C := X.C)) e).symm.trans
        (hr.self_braiding_eq_twist i (fusionFPDim_rep_of_invertible ℂ i inv)))
  obtain ⟨f,hf⟩ := isometry_four (fusionForm ℂ X.C) u q card
  exact CyclicMetric.equivalent_of_form (CyclicMetric.cocycle 1) f hf

end CatLib.ModularHeight
