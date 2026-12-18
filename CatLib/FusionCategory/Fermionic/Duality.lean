/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:36:39 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Orbits

/-! # Duality and inverse twists on fermion orbits -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2

variable (B : Sector r)

theorem twist_sq (i : L) : t (B.flip i) ^ 2 = t i ^ 2 := by
  rw [B.twist, neg_sq]

/-- No simple has its dual on the opposite sheet of its own orbit. -/
theorem dual_ne_flip (i : L) : fusionDualClass ℂ i ≠ B.flip i := by
  intro h
  have e := ribbonTwist_dual r i
  rw [h, B.twist] at e
  have z : t i = 0 := by linear_combination -e / 2
  simpa [z] using ribbonTwist_norm_one r i

include B in
theorem inverse_gauss : ∑ i : L, (t i)⁻¹ * d i ^ 2 = 0 := by
  rw [B.pairs]
  exact Finset.sum_eq_zero fun a _ => by rw [B.twist, B.dimension, inv_neg]; ring

end CatLib.Fermionic.Sector
