/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:45 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBottomMap
public import CatLib.RepresentationTheory.SpechtOpposite

/-! # Restriction of row and column sums to the lower diagram -/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra Classical
variable {n : ℕ} {p : Nat.Partition n} (k : Type) [Field k]

theorem Tableau.mul_rowSum (T : Tableau p) (g : T.rows) :
    MonoidAlgebra.of k _ g.val * T.rowSum k = T.rowSum k := by
  rw [Tableau.rowSum,Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => (map_mul _ g.val a.val).symm

variable (p)
local notation "T" => tableau p
local notation "U" => tableau (tail p)
local notation "V" => Colors k n (depth p)
local notation "ρ" => colors k n (depth p)
local notation "B" => bottomMap p k

theorem rows_right (v : V) :
    (B) ((ρ) ((T).rowSum k) v) * (U).rowSum k =
      (Fintype.card (U).rows : k) • (B) ((ρ) ((T).rowSum k) v) := by
  let w := (ρ) ((T).rowSum k) v
  have fix (g : (U).rows) : (B) w * MonoidAlgebra.of k _ g.val = (B) w := by
    rw [← inv_inv g.val,← bottomMap_up]
    let r : (T).rows := ⟨_,up_row p g⁻¹⟩
    change (B) ((ρ) (MonoidAlgebra.of k _ r.val) ((ρ) ((T).rowSum k) v)) = _
    rw [← Module.End.mul_apply,← map_mul,Tableau.mul_rowSum]
  change (B) w * (U).rowSum k = _ • (B) w
  rw [Tableau.rowSum,Finset.mul_sum]
  simp only [fix,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem rows_left (v : V) :
    (B) ((ρ) ((T).rowSum k) v) * (U).rowSum k =
      (Fintype.card (T).rows : k) • ((B) v * (U).rowSum k) := by
  have fixed (g : (T).rows) :
      (B) ((ρ) (MonoidAlgebra.of k _ g.val) v) * (U).rowSum k = (B) v * (U).rowSum k := by
    obtain ⟨u,h⟩ := down_row p g
    rw [bottomMap_color p k _ u.val h,mul_assoc]
    exact congrArg ((B) v * ·) ((U).mul_rowSum k u⁻¹)
  rw [show (T).rowSum k = ∑ g : (T).rows, MonoidAlgebra.of k _ g.val from rfl,
    map_sum,LinearMap.sum_apply,map_sum,Finset.sum_mul]
  simp only [fixed,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem columns_right (v : V) :
    (B) ((ρ) ((T).columnSum k) v) * (U).columnSum k =
      (Fintype.card (U).columns : k) • (B) ((ρ) ((T).columnSum k) v) := by
  let w := (ρ) ((T).columnSum k) v
  have fix (c : (U).columns) : (B) w * (sign k c.val • MonoidAlgebra.of k _ c.val⁻¹) = (B) w := by
    rw [mul_smul_comm,← bottomMap_up]
    let d : (T).columns := ⟨_,up_col p c⟩
    have e : sign k d.val = sign k c.val := by
      change sign k (up p c.val) = sign k c.val
      rw [sign,up,Perm.sign_extendDomain]
      rfl
    have h : sign k c.val * sign k c.val = 1 := by
      have inv : sign k c.val⁻¹ = sign k c.val := by rw [sign,Perm.sign_inv,sign]
      conv_lhs => lhs; rw [← inv]
      rw [← sign_mul,inv_mul_cancel]
      simp [sign]
    change sign k c.val • (B) ((ρ) (MonoidAlgebra.of k _ d.val) ((ρ) ((T).columnSum k) v)) = _
    rw [← Module.End.mul_apply,← map_mul,Tableau.mul_columnSum,map_smul,
      LinearMap.smul_apply,map_smul,smul_smul,e,h,one_smul]
  change (B) w * (U).columnSum k = _ • (B) w
  rw [← reverse_columnSum k (U),Tableau.columnSum,map_sum,Finset.mul_sum]
  simp only [map_smul,reverse_of,fix,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

end CatLib.Specht
