/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:45:29 +08:00
-/
module

public import CatLib.Models.WZW.AllTypes
public import CatLib.Models.WZW.Fields.WeightClass
public import CatLib.Models.SlTwo.Fields.Sine
public import CatLib.Modular.VerlindeField

/-! # The nonreal Verlinde fields in Proposition 4.7 -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {k : ℕ}

/-- The categorical field in Equation (39) for the quantum group model. -/
abbrev eigenvalueField (t : DynkinType) (k : ℕ) : IntermediateField ℚ ℂ :=
  verlindeField (RibbonCategory.ribbon (C := W t k))

theorem nonreal (h : ∃ a : Weight t k, t.charge k a ≠ a) (m : ℕ) :
    ¬ eigenvalueField t k ≤ SlTwo.realField m := by
  intro le
  obtain ⟨a,ha⟩ := h
  apply ha
  apply (quantumModel t k).labels.injective
  rw [quantumModel_labels_charge]
  apply (verlindeField_real_iff _ (quantumModel t k).modular.modular).mp
  intro z hz
  have mem := le hz
  clear hz
  unfold SlTwo.realField at mem
  induction mem using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact Complex.conj_ofReal _
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

theorem nonreal_D (n : ℕ) (hn : 4 ≤ n) (odd : Odd n) (hk : 1 ≤ k) (m : ℕ) :
    ¬ eigenvalueField (.D n hn) k ≤ SlTwo.realField m :=
  nonreal (nonselfdual_D n hn odd hk) m

theorem nonreal_E₆ (hk : 1 ≤ k) (m : ℕ) :
    ¬ eigenvalueField .E₆ k ≤ SlTwo.realField m :=
  nonreal (nonselfdual_E₆ hk) m

end CatLib.WZW
