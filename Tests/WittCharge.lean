/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:11:30 +08:00
-/
import CatLib.FusionCategory.Witt.Positive

/-! # Clients for positive twists, Gauss sums and central charge -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.FusionCenter

section
variable {X Y : Model ℂ} [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
  {r : RibbonStructure X.C} {s : RibbonStructure Y.C}
  (hr : PositiveRibbon r) (hs : PositiveRibbon s)

example : ‖multiplicativeCentralCharge r‖ = 1 :=
  multiplicativeCentralCharge_norm r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)

example (E : LinearBraidedEquivalence ℂ X.C Y.C) :
    multiplicativeCentralCharge r = multiplicativeCentralCharge s :=
  hr.charge_eq hs E

example {B : Type 1} [Category.{0} B] [FusionCategory ℂ B] (pu : IsPseudoUnitary B)
    (p : Product X Y.reverse (Witt.center ℂ B)) :
    multiplicativeCentralCharge r = multiplicativeCentralCharge s :=
  charge_eq_of_center_product pu p hr hs
end

#print axioms CatLib.Witt.gaussSum_mul_conj
#print axioms CatLib.FusionCenter.gaussSum_mul_conj
#print axioms multiplicativeCentralCharge_eq
#print axioms multiplicativeCentralCharge_norm
#print axioms center_centralCharge
#print axioms pseudoUnitary_iff_positiveRibbon
#print axioms PositiveRibbon.unique_twist
#print axioms PositiveRibbon.charge_eq
#print axioms Witt.Product.charge_mul
#print axioms Witt.charge_eq_of_center_product

section
variable {X Y Z : Model ℂ} [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    [Fintype (SimpleClass Z.C)] {r : RibbonStructure X.C} {s : RibbonStructure Y.C}
    {t : RibbonStructure Z.C} (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t)

example (w : Product X Y Z) :
    ribbonTwistLevel t = Nat.lcm (ribbonTwistLevel r) (ribbonTwistLevel s) :=
  w.twistLevel_lcm hr hs ht

example (w : Product X Y Z) (n : ℤ) :
    higherCentralCharge t n = higherCentralCharge r n * higherCentralCharge s n :=
  w.higherCentralCharge_mul hr hs ht n

example (w : Product X Y.reverse Z) (n : ℤ) :
    integerGaussSum t n = integerGaussSum r n * integerGaussSum s (-n) := by
  rw [Witt.integerGaussSum_mul_conj w hr hs ht, integerGaussSum_neg]

example (E : LinearBraidedEquivalence ℂ X.C Y.C) (n : ℤ) :
    higherCentralCharge r n = higherCentralCharge s n :=
  hr.higherCentralCharge_eq hs E n
end

#print axioms Witt.Product.twistLevel_lcm
#print axioms Witt.Product.higherCentralCharge_mul
#print axioms Witt.higherCentralCharge_mul_conj
#print axioms PositiveRibbon.higherCentralCharge_eq
