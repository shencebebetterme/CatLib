/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:39:04 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PerronFourier
public import CatLib.FusionCategory.Indicators.CharacterParity
public import CatLib.FusionCategory.Indicators.CharacterCoefficient
public import CatLib.FusionCategory.Codegree.RowOrbit

/-!
# Indicator coefficients of integral rows outside the dimension orbit

For a rational indicator coefficient the complement bound applies to
a singleton. At formal codegree four, parity makes this a half-integer
and in degree at least two only the values 0 and ±1/2 remain.
This uses the estimate of Palcoux, *Grothendieck rings of complex
fusion categories, rank 5*, §5.3, in arbitrary rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CharacterProjector Codegree FusionCenter
open scoped Classical
attribute [local instance] dimensionField_finite
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ))
    (χ : GrothendieckRing C →+* ℂ)
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C:=C) ℂ))
local notation "K" => dimensionField C

include hs hp

theorem indicatorCoefficient_bound (out : χ ∉ rowOrbit d) {a : ℚ}
    (val : indicatorCoefficient p χ = (a:ℂ)) :
    (Module.finrank ℚ (K):ℝ) * (a:ℝ)^2 ≤ 1 := by
  let := Fintype.ofFinite ((K) ≃ₐ[ℚ] (K))
  let Y : Unit ↪ R := ⟨fun _ => χ,fun i j _ => Subsingleton.elim i j⟩
  have disj (g : (K) ≃ₐ[ℚ] (K)) (j : Unit) : pivotalOrbit p hs g ≠ Y j := by
    rw [pivotalOrbit_eq p hs hp]
    change _ ≠ χ
    intro h
    exact out (h ▸ comp_mem_rowOrbit d (dimensionFieldLift C g))
  have bound := perron_complement_bound p hs hp Y disj (fun _ => a) (fun _ => val)
  have q : ‖(a:ℂ)‖^2 = (a:ℝ)^2 := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [Fintype.sum_unique,q] using (le_add_of_nonneg_left (sq_nonneg _)).trans bound

theorem indicatorCoefficient_four (out : χ ∉ rowOrbit d) (hi : 2 ≤ Module.finrank ℚ (K))
    (h : dualCodegree χ = 4)
    (int : ∀ i : I, ∃ a : ℤ, χ (GrothendieckRing.of i.rep) = a) :
    indicatorCoefficient p χ = -1/2 ∨ indicatorCoefficient p χ = 0 ∨
      indicatorCoefficient p χ = 1/2 := by
  obtain ⟨z,hz⟩ := indicator_even p χ (n:=4) (by simpa using h) int (by decide)
  have val : indicatorCoefficient p χ = (((z:ℚ)/2:ℚ):ℂ) := by
    rw [indicatorCoefficient,hz,h]
    push_cast
    ring
  have b := indicatorCoefficient_bound p hs hp χ out val
  push_cast at b
  have k : (2:ℝ) ≤ Module.finrank ℚ (K) := by exact_mod_cast hi
  have le : (z:ℝ)^2 ≤ 2 := by
    linarith only [b,mul_le_mul_of_nonneg_right k (sq_nonneg ((z:ℝ)/2))]
  have l : z^2 ≤ 2 := by exact_mod_cast le
  have s : z = -1 ∨ z = 0 ∨ z = 1 := by
    by_contra! w
    rcases (show z ≤ -2 ∨ 2 ≤ z by omega) with t|t <;> nlinarith
  rcases s with rfl|rfl|rfl <;> norm_num [val]

end CatLib.IntrinsicSphericalization
