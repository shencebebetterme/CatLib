/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:27:33 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimePowerDouble
public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.FusionCategory.Dimension.MoritaIntegrality

/-! # The positive charge classifies modular categories of dimension three -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter Limits
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {X Y : Model ℂ}

theorem anisotropic_of_lt_four (d : fusionGlobalFPDim (C:=X.C) ℂ < 4) :
    IsCompletelyAnisotropic ℂ X.C := by
  intro A m h
  by_contra n
  let _ := LocalModules.braidedFusion ℂ A h
  let _ := (LocalModules.braidedFusion ℂ A h).rigid
  have q := LocalModules.four_mul_globalFPDim_le ℂ A h X.nd n
  linarith [one_le_fusionGlobalFPDim ℂ (LocalModules A)]

variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}

theorem class_eq_of_prime_dimension {p : ℕ} (hp : p.Prime)
    (dx : fusionGlobalFPDim (C:=X.C) ℂ = (p:ℝ))
    (dy : fusionGlobalFPDim (C:=Y.C) ℂ = (p:ℝ))
    (a : PositiveRibbon r) (b : PositiveRibbon s)
    (eq : multiplicativeCentralCharge r = multiplicativeCentralCharge s) :
    classOf X = classOf Y := by
  suffices ∀ Z : Model ℂ, Product X Y.reverse Z → classOf X = classOf Y from
    this _ (X.tensorProduct Y.reverse)
  intro Z w
  let _ := SimpleClass.fintype ℂ Z.C
  have i := w.integral (integral_of_pointed ℂ (FusionGrading.pointed_of_prime_globalFPDim hp dx))
    (integral_of_pointed ℂ (FusionGrading.pointed_of_prime_globalFPDim (C:=Y.C) hp dy))
  have d : fusionGlobalFPDim (C:=Z.C) ℂ = ((p^(1*2) : ℕ) : ℝ) := by
    rw [←w.globalFPDim,dx]
    change (p:ℝ) * fusionGlobalFPDim (C:=Y.C) ℂ = _
    rw [dy,one_mul,Nat.cast_pow,pow_two]
  obtain ⟨t,h⟩ := integral_positive (X:=Z) i
  have c : multiplicativeCentralCharge t = 1 := by
    rw [charge_mul_conj w a b h,eq,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      multiplicativeCentralCharge_norm s (s.isModular_iff_isMugerNondegenerate.mpr Y.nd),
      one_pow,Complex.ofReal_one]
  have z := class_zero_of_prime_power_charge_one (X:=Z) hp d i h c
  rw [←w.add,reverse_class,←sub_eq_add_neg] at z
  exact sub_eq_zero.mp z

theorem equivalence_three (dx : fusionGlobalFPDim (C:=X.C) ℂ = 3)
    (dy : fusionGlobalFPDim (C:=Y.C) ℂ = 3)
    (a : PositiveRibbon r) (b : PositiveRibbon s)
    (eq : multiplicativeCentralCharge r = multiplicativeCentralCharge s) :
    Nonempty (LinearBraidedEquivalence ℂ X.C Y.C) := by
  apply anisotropic_unique (X:=X) (Y:=Y)
    (class_eq_of_prime_dimension (X:=X) (Y:=Y) (by decide : Nat.Prime 3)
      (by simpa using dx) (by simpa using dy) a b eq)
  · exact anisotropic_of_lt_four (X:=X) (by rw [dx]; norm_num)
  · exact anisotropic_of_lt_four (X:=Y) (by rw [dy]; norm_num)

end CatLib.Witt
