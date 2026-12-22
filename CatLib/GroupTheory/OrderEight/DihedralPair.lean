/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:28:22 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.KleinRestriction
public import CatLib.GroupTheory.RootableUnits
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A multiplier detected by every reflection and the half-turn -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup ScalarCocycle
variable {n : ℕ} {k : Type} [Field k]
local notation "D" => DihedralGroup n

def translation (i : ZMod n) : MulAut (D) where
  toFun
    | r a => r a
    | sr a => sr (i+a)
  invFun
    | r a => r a
    | sr a => sr (-i+a)
  left_inv := by rintro (a|a) <;> simp
  right_inv := by rintro (a|a) <;> simp
  map_mul' := by rintro (a|a) (b|b) <;> simp [add_assoc,add_sub_assoc]; abel

def signCocycle (χ : ZMod n →+ Additive kˣ) : scalarCocycles (D) kˣ :=
  ⟨(fun x y => match x,y with
    | _,r _ => 1
    | r i,sr _ => (χ i).toMul
    | sr i,sr _ => (χ i).toMul),by
      intro x y t
      cases x <;> cases y <;> cases t <;>
        simp [sub_eq_add_neg,mul_comm]⟩

variable [NeZero n] [IsAlgClosed k] [CharZero k]
local notation "B" => DihedralGroup (2*n)

variable (k) in
theorem detects_pair (i : ZMod (2*n)) : Detects k (sr i) (r n) := by
  let := rootableByUnitsOfIsAlgClosed k
  have two : (n : ZMod (2*n)) + n = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,two_mul,Nat.cast_add] using (ZMod.natCast_self (2*n))
  refine ⟨?_,?_,?_,?_⟩
  · rw [sr_mul_r,r_mul_sr,sr.injEq,sub_eq_add_neg,← eq_neg_iff_add_eq_zero.mpr two]
  · rw [r_mul_r,two,r_zero]
  · intro j e
    have h : classes _ _ (pull (translation i) j) = 1 := by
      apply (ScalarCocycle.dihedral (n := n) _).mpr
      simpa [pull,translation] using e
    have t := pull_congr (translation i)⁻¹ (h.trans (map_one _).symm)
    rw [show pull (translation i)⁻¹ (pull (translation i) j) = j by
      apply Subtype.ext; funext x y; simp [pull]] at t
    exact t.trans (map_one _)
  · obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (2*n)
    let e := (hζ.isUnit_unit (NeZero.ne (2*n))).zmodEquivZPowers
    let χ := (Subgroup.zpowers _).subtype.toAdditive.comp e.toAddMonoidHom
    have inj : Function.Injective χ := fun _ _ h =>
      e.injective (Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul h)))
    refine ⟨signCocycle χ,fun h => ?_⟩
    change 1 = (χ n).toMul at h
    have t : (n : ZMod (2*n)) = 0 := inj (by rw [map_zero]; exact congrArg Additive.ofMul h.symm)
    have v := congrArg ZMod.val t
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := NeZero.pos n; omega),ZMod.val_zero] at v
    exact NeZero.ne n v

end CatLib.Dihedral