/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:46:39 +08:00
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.EquivFin

/-! # The cycles of an arbitrary integer shift on a finite word -/

@[expose] public section
namespace CatLib.HopfIndicator.Cyclic
open scoped Fin.NatCast
variable (n : ℕ) [NeZero n] (r : ℤ)

abbrev count := n.gcd r.natAbs
abbrev period := n / count n r

instance : NeZero (count n r) := ⟨(Nat.gcd_pos_of_pos_left _ (NeZero.pos n)).ne'⟩

theorem order : addOrderOf (r : ZMod n) = period n r := by
  cases r with
  | ofNat a => rw [Int.ofNat_eq_natCast,Int.cast_natCast]; exact ZMod.addOrderOf_coe a (NeZero.ne n)
  | negSucc a =>
    rw [Int.cast_negSucc,addOrderOf_neg]
    exact ZMod.addOrderOf_coe (a+1) (NeZero.ne n)

instance : NeZero (period n r) := by
  rw [← order]
  exact ⟨(addOrderOf_pos _).ne'⟩

omit [NeZero n] in
theorem size : count n r * period n r = n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

def shift (i : Fin n) : Fin n := (ZMod.finEquiv n).symm (ZMod.finEquiv n i + r)

theorem shift_apply (i : Fin n) : ZMod.finEquiv n (shift n r i) = ZMod.finEquiv n i + r :=
  (ZMod.finEquiv n).apply_symm_apply _

theorem shift_nat (j : ℕ) (i : Fin n) : shift n j i = i + (j : Fin n) := by
  apply (ZMod.finEquiv n).injective
  rw [shift_apply,map_add,Int.cast_natCast]
  congr 1
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- Zero-based index a + br, reduced modulo the length. -/
def slot (a : Fin (count n r)) (b : Fin (period n r)) : Fin n :=
  (ZMod.finEquiv n).symm ((a.val : ZMod n) + b.val • (r : ZMod n))

theorem slot_apply (a : Fin (count n r)) (b : Fin (period n r)) :
    ZMod.finEquiv n (slot n r a b) = (a.val : ZMod n) + b.val • (r : ZMod n) :=
  (ZMod.finEquiv n).apply_symm_apply _

theorem slot_shift (a : Fin (count n r)) (b : Fin (period n r)) :
    shift n r (slot n r a b) = slot n r a (finRotate _ b) := by
  apply (ZMod.finEquiv n).injective
  rw [shift_apply,slot_apply,slot_apply,add_assoc,← succ_nsmul,finRotate_apply]
  congr 1
  have u : (b + 1).val = (b.val+1) % period n r := by
    exact Nat.add_mod_mod _ _ _
  rw [u]
  exact (order n r ▸ mod_addOrderOf_nsmul (r : ZMod n) (b.val+1)).symm

theorem slot_injective : Function.Injective (Function.uncurry (slot n r)) := by
  rintro ⟨a,b⟩ ⟨d,e⟩ h
  have he := congrArg (ZMod.finEquiv n) h
  simp only [Function.uncurry,slot_apply] at he
  have hd : count n r ∣ n := Nat.gcd_dvd_left _ _
  have hr : (r : ZMod (count n r)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
      exact Nat.gcd_dvd_right _ _)
  have v := congrArg (ZMod.castHom hd (ZMod (count n r))) he
  simp only [map_add,map_natCast,map_nsmul,map_intCast,hr,smul_zero,add_zero] at v
  have w := congrArg ZMod.val v
  rw [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt d.isLt] at w
  obtain rfl : a = d := Fin.ext w
  have hb : b.val < addOrderOf (r : ZMod n) := by rw [order]; exact b.isLt
  have hf : e.val < addOrderOf (r : ZMod n) := by rw [order]; exact e.isLt
  exact Prod.ext rfl (Fin.ext (nsmul_injOn_Iio_addOrderOf hb hf (add_left_cancel he)))

noncomputable def slots : Fin (count n r) × Fin (period n r) ≃ Fin n :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨slot_injective n r,by simp only [Fintype.card_prod,Fintype.card_fin,size]⟩)

end CatLib.HopfIndicator.Cyclic
