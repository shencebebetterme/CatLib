/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:57:32 +08:00
-/
module

public import CatLib.ModularFunctor.GradedSurgery
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # Sign degrees and characteristic sublinks

A sign degree specifies the components having negative monodromy. The
multiplicative characteristic equation on degrees becomes the usual
mod-two condition for this sublink.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The negative entries are exactly the chosen components. -/
def sublinkEquiv : Finset ι ≃ (ι → ℤˣ) where
  toFun s i := if i ∈ s then -1 else 1
  invFun y := univ.filter (fun i => y i = -1)
  left_inv s := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  right_inv y := by
    funext i
    rcases Int.units_eq_one_or (y i) with hi|hi <;> simp [hi]

/-- The parity equation for the selected components of a linking matrix. -/
def IsCharacteristicSublink (A : Matrix ι ι ℤ) (s : Finset ι) : Prop :=
  ∀ i, ∑ j ∈ s, A i j ≡ A i i [ZMOD 2]

/-- The contribution of the selected components is a power of their total linking. -/
theorem sublink_prod_zpow {G : Type*} [CommGroup G] (c : G) (s : Finset ι)
    (A : Matrix ι ι ℤ) (i : ι) :
    ∏ j, (if j ∈ s then c else 1) ^ A i j = c ^ ∑ j ∈ s, A i j := by
  calc
    _ = ∏ j ∈ s, c ^ A i j := by
      refine Eq.trans (prod_subset (subset_univ s) ?_).symm ?_
      · intro j _ hj
        simp [hj]
      · exact prod_congr rfl (fun j hj => by simp [hj])
    _ = c ^ ∑ j ∈ s, A i j := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, zpow_add]

theorem sublink_characteristic_iff (A : Matrix ι ι ℤ) (s : Finset ι) :
    IsCharacteristic A (-1 : ℤˣ) (sublinkEquiv s) ↔ IsCharacteristicSublink A s := by
  have ord : orderOf (-1 : ℤˣ) = 2 := by
    rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ringChar.eq_zero]
    decide
  have pow (i : ι) :
      ∏ j, sublinkEquiv s j ^ A i j = (-1 : ℤˣ) ^ ∑ j ∈ s, A i j := by
    exact sublink_prod_zpow (-1 : ℤˣ) s A i
  simp only [IsCharacteristic, IsCharacteristicSublink, pow, zpow_eq_zpow_iff_modEq, ord,
    Nat.cast_ofNat]

theorem sum_characteristic_sublinks {k : Type*} [AddCommMonoid k]
    (A : Matrix ι ι ℤ) (F : (ι → ℤˣ) → k) :
    ∑ y with IsCharacteristic A (-1 : ℤˣ) y, F y =
      ∑ s with IsCharacteristicSublink A s, F (sublinkEquiv s) := by
  rw [sum_filter, sum_filter]
  symm
  exact Fintype.sum_equiv sublinkEquiv _ _ fun s => by simp only [sublink_characteristic_iff]

end CatLib.ModularFunctor.GradedSurgery
