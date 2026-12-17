/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:02:02 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.TensorFunctors
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Finiteness of braided autoequivalence classes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

instance BraidedAutEquivClass.finite : Finite (BraidedAutEquivClass k C) := by
  let R (a : BraidedAutEquivClass k C) : LinearBraidedEquivalence k C C := Quotient.out a
  apply finite_of_pairwise_tensorFunctors k (fun a => (R a).equiv.functor)
  intro a b e mon
  have z : BraidedAutEquivClass.of (R a) = BraidedAutEquivClass.of (R b) :=
    BraidedAutEquivClass.of_eq_iff.mpr ⟨e,mon⟩
  exact (Quotient.out_eq a).symm.trans (z.trans (Quotient.out_eq b))

end CatLib
