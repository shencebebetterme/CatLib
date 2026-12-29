/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:28:27 +08:00
-/
module

public import CatLib.Models.Ising.Indices
public import CatLib.FusionCategory.Witt.PointedIsingCoordinates
public import CatLib.FusionCategory.Witt.TensorList

/-! # The eight braided Ising categories inside the Witt group

The index of the actual fermion extension is the odd Kitaev index.
Thus the Witt class recognizes a braided Ising category, and addition
of the indices computes the class of an arbitrary Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Witt TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- The even half of the kernel is exactly its intersection with
the pointed subgroup. -/
theorem SuperWitt.isingEquiv_pointed_iff (a : ZMod 16) :
    (SuperWitt.isingEquiv a).val ∈ pointedSubgroup ℂ ↔ Even a.val := by
  rw [SuperWitt.isingEquiv_val]
  constructor
  · intro h
    apply Nat.not_odd_iff_even.mp
    intro o
    exact Signature.ising_not_pointed
      ((Fermionic.odd_inverse o) ▸ (pointedSubgroup ℂ).nsmul_mem h (a.val^3))
  rintro ⟨i,h⟩
  rw [h,← mul_two, mul_smul]
  exact (pointedSubgroup ℂ).nsmul_mem Signature.square_pointed _

namespace Ising

namespace Charge

/-- The index of the matrix realization with its distinguished fermion. -/
def wittIndex (z : Charge) : ZMod 16 :=
  Mext.index (Additive.ofMul (Sixteen.Model.extension (Sixteen.isingExtensionData z.property)).cls)

theorem wittIndex_phase (z : Charge) : ζ ^ z.wittIndex.val = (z : ℂ) := by
  let := SimpleClass.fintype ℂ z.model.C
  exact (HalfCharges.phase z.wittIndex).symm.trans ((Mext.chargePhase_cls
    (Sixteen.Model.extension (Sixteen.isingExtensionData z.property)) z.positive).trans z.charge)

theorem wittIndex_odd (z : Charge) : Odd z.wittIndex.val := by
  apply Nat.not_even_iff_odd.mp
  intro h
  have e := z.property
  rw [← z.wittIndex_phase, ← pow_mul, mul_comm, pow_mul, ζ_pow_eight,h.neg_one_pow] at e
  norm_num at e

@[simp] theorem wittIndex_indexed (n : ℤ) (h : Odd n) : (indexed n h).wittIndex = n := by
  let m := (indexed n h).wittIndex
  have p : Sixteen.Kitaev.phase m.val = Sixteen.Kitaev.phase n := by
    rw [Sixteen.Kitaev.phase,HalfCharges.phase_int,zpow_natCast]
    exact (indexed n h).wittIndex_phase
  have q := (ZMod.intCast_eq_intCast_iff _ _ 16).mpr ((Sixteen.Kitaev.phase_eq_iff _ _).mp p)
  simpa [m] using q

/-- Actual charged models occupy exactly the odd residues. -/
def oddEquiv : Charge ≃ {a : ZMod 16 // Odd a.val} where
  toFun z := ⟨z.wittIndex,z.wittIndex_odd⟩
  invFun a := indexed a.val.val (by exact_mod_cast a.property)
  left_inv z := by
    apply Subtype.ext
    exact (indexed_val _ _).trans (by rw [zpow_natCast]; exact z.wittIndex_phase)
  right_inv a := by
    apply Subtype.ext
    simp

theorem class_eq_index (z : Charge) :
    classOf z.model = (SuperWitt.isingEquiv z.wittIndex).val := by
  rw [SuperWitt.isingEquiv_val]
  exact Mext.witt_index (Sixteen.Model.extension (Sixteen.isingExtensionData z.property))

theorem class_eq_iff (z w : Charge) :
    classOf z.model = classOf w.model ↔ z = w := by
  rw [class_eq_index,class_eq_index,← Subtype.ext_iff,SuperWitt.isingEquiv.injective.eq_iff]
  exact ⟨fun h => oddEquiv.injective (Subtype.ext h),congrArg _⟩

theorem class_coordinates (z : Charge) :
    classOf z.model = (pointedIsingCoordinates ((z.wittIndex,0),0)).val := by
  simp [class_eq_index,SuperWitt.isingEquiv_val]

end Charge

theorem indexed_class (n : ℤ) (h : Odd n) :
    classOf (indexed n h).model = n • classOf model := by
  rw [Charge.class_eq_index,Charge.wittIndex_indexed,
    show (n : ZMod 16) = n • (1 : ZMod 16) by simp,map_zsmul,SuperWitt.isingEquiv_one]
  rfl

namespace Marking

variable {X Y : Witt.Model ℂ}

theorem witt_class (Q : Marking X.C) : classOf X = (SuperWitt.isingEquiv Q.charge.wittIndex).val :=
  (of_equivalence (X:=X) (Y:=Q.charge.model) Q.equivalence).trans Q.charge.class_eq_index

/-- Witt equivalence already detects braided equivalence on Ising categories. -/
theorem witt_iff_braided (Q : Marking X.C) (R : Marking Y.C) :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence ℂ X.C Y.C) := by
  rw [of_equivalence (X:=X) (Y:=Q.charge.model) Q.equivalence,
    of_equivalence (X:=Y) (Y:=R.charge.model) R.equivalence,Charge.class_eq_iff,
    Q.braided_iff_charge R]

end Marking

/-- The nonpointed part of the kernel has one and only one charged
representative for every Witt class. -/
theorem existsUnique_charge_iff (x : WittGroup ℂ) :
    (∃! z : Charge, classOf z.model = x) ↔
      x ∈ isingSubgroup ℂ ∧ x ∉ pointedSubgroup ℂ := by
  rw [← Fermionic.kernel_eq_isingSubgroup]
  constructor
  · rintro ⟨z,rfl,_⟩
    rw [Charge.class_eq_index, SuperWitt.isingEquiv_pointed_iff]
    exact ⟨(SuperWitt.isingEquiv _).property,Nat.not_even_iff_odd.mpr z.wittIndex_odd⟩
  rintro ⟨h,np⟩
  obtain ⟨a,e⟩ := SuperWitt.isingEquiv.surjective ⟨x,h⟩
  have p : (SuperWitt.isingEquiv a).val = x := congrArg Subtype.val e
  have o : Odd a.val := Nat.not_even_iff_odd.mp (fun he =>
    np (p ▸ (SuperWitt.isingEquiv_pointed_iff a).mpr he))
  obtain ⟨z,w⟩ := Charge.oddEquiv.surjective ⟨a,o⟩
  have t : z.wittIndex = a := congrArg Subtype.val w
  have s : classOf z.model = x := by rw [Charge.class_eq_index,t,p]
  exact ⟨z,s,fun y u => (Charge.class_eq_iff y z).mp (u.trans s.symm)⟩

theorem tensorList_class (L : List Charge) :
    classOf (Witt.Model.tensorList (L.map Charge.model)) =
      (SuperWitt.isingEquiv (L.map Charge.wittIndex).sum).val := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,Witt.Model.tensorList,Witt.tensor_class,
      ih,x.class_eq_index,List.map_cons,List.sum_cons,add_comm,map_add]
    rfl

theorem tensorList_class_eq_iff (L M : List Charge) :
    classOf (Witt.Model.tensorList (L.map Charge.model)) =
      classOf (Witt.Model.tensorList (M.map Charge.model)) ↔
      (L.map Charge.wittIndex).sum = (M.map Charge.wittIndex).sum := by
  rw [tensorList_class,tensorList_class,← Subtype.ext_iff,SuperWitt.isingEquiv.injective.eq_iff]

/-- The parity of the number of factors detects whether the product
has a pointed Witt representative. -/
theorem tensorList_pointed_iff (L : List Charge) :
    classOf (Witt.Model.tensorList (L.map Charge.model)) ∈ pointedSubgroup ℂ ↔
      Even L.length := by
  rw [tensorList_class,SuperWitt.isingEquiv_pointed_iff,Nat.even_iff,Nat.even_iff]
  induction L with
  | nil => simp
  | cons z L ih =>
    have h := Nat.odd_iff.mp z.wittIndex_odd
    rw [List.map_cons,List.sum_cons,ZMod.val_add,List.length_cons]
    omega

theorem tensorList_ising_iff (L : List Charge) :
    (∃! z : Charge, classOf z.model =
      classOf (Witt.Model.tensorList (L.map Charge.model))) ↔ Odd L.length := by
  rw [existsUnique_charge_iff, tensorList_pointed_iff,
    ← Fermionic.kernel_eq_isingSubgroup,tensorList_class,Nat.not_even_iff_odd]
  exact and_iff_right (SuperWitt.isingEquiv _).property

end Ising
end CatLib
