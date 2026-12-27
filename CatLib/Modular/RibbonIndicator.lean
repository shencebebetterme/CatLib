/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 10:19:58 +08:00
-/
module

public import CatLib.Modular.Data.Indicator
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.Modular.TwistPeriod
public import CatLib.Modular.VerlindeOver

/-! # The common twist period detected by fusion rules

The Bantay formula uses the multiplicities of simple objects in tensor
products, the twists and the simple dimensions. Neither invertibility of
the Hopf link matrix nor positivity of the dimensions enters the period
test. The numerical argument also applies to a degenerate braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r
local notation "D" => ∑ a : L, d a ^ 2

/-- The numerator of the Bantay formula computed on the original simple
classes, with the same tensor order as the fusion multiplicities. -/
abbrev ribbonIndicatorNumerator (n : ℕ) (a : L) : k :=
  ModularData.bantaySum (fun i j z : L => fusionMultiplicity k i.rep j.rep z.rep) d t n a

local notation "ν" => ribbonIndicatorNumerator k r

/-- The ribbon dimension character of the fusion ring. -/
theorem ribbonSimpleDimension_mul_over (i j : L) :
    d i * d j = ∑ z : L, (fusionMultiplicity k i.rep j.rep z.rep : k) * d z := by
  have h := sMatrix_product_over k r (fusionUnitClass k) i j
  simpa only [sMatrix_vacuum_over, ribbonDimension_vacuum_over, one_mul, mul_one] using h

variable [CharZero k]

/-- To test all simple twists at once, it suffices to sum the indicator
numerators against the dimension character. -/
theorem ribbonTwistLevelOver_dvd_iff_bantay_mass (n : ℕ) :
    ribbonTwistLevelOver k r ∣ n ↔ (∑ a : L, ν n a * d a) = D ^ 2 := by
  let := AdmitsFusion.ofExisting k C
  rw [ribbonTwistLevelOver_dvd_iff]
  exact (ModularData.sum_bantaySum_mul_dim_eq_iff (N := fun i j z : L => fusionMultiplicity k i.rep j.rep z.rep)
    («d» := d) (θ := t)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => TensorCategory.fusionCoeff_comm k x.rep y.rep z.rep)
    (ribbonSimpleDimension_mul_over k r) (ribbonSimpleDimensionOver_ne_zero k r)
    (fun x => by rw [SimpleClass.dual_eq_fusionDualClass, ribbonSimpleDimension_dual_over])
    (fun i => twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i))
    (twistScalar_vacuum_over k r) n).symm

/-- A period can equivalently be checked on every simple label separately. -/
theorem ribbonTwistLevelOver_dvd_iff_bantay (n : ℕ) :
    ribbonTwistLevelOver k r ∣ n ↔ ∀ a : L, ν n a = D * d a := by
  let := AdmitsFusion.ofExisting k C
  constructor
  · intro hn a
    exact ModularData.bantaySum_of_pow_eq_one (N := fun i j z : L => fusionMultiplicity k i.rep j.rep z.rep)
      («d» := d) (θ := t)
      (SimpleClass.fusionCoeff_dual_frobenius k)
      (fun x y z => TensorCategory.fusionCoeff_comm k x.rep y.rep z.rep)
      (ribbonSimpleDimension_mul_over k r)
      (fun x => by rw [SimpleClass.dual_eq_fusionDualClass, ribbonSimpleDimension_dual_over])
      ((ribbonTwistLevelOver_dvd_iff k r n).mp hn) a
  · intro h
    rw [ribbonTwistLevelOver_dvd_iff_bantay_mass, sq D, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [h z, sq, mul_assoc]

end CatLib.FusionCenter
