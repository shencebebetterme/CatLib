/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:37:41 +08:00
-/
module

public import CatLib.NumberTheory.PrimePowerTrace

/-! # A parity test for roots of unity in normalized sums -/

@[expose] public section
noncomputable section
namespace CatLib.TorsionParity
open Finset
open scoped Classical
local notation "O" => integralClosure ℤ ℂ

private theorem two_not_unit : ¬ IsUnit ((2:ℕ) : O) := by
  intro e
  have h := integer_dvd_of_algebraic_dvd (by decide : 0 < 2) (m:=1) e.dvd
  norm_num at h

/-- The only roots of unity congruent to 1 modulo twice the algebraic
integers are the two signs. -/
theorem square_one (x : O) (hx : IsOfFinOrder x) (h : (2 : O) ∣ x-1) : x^2 = 1 := by
  have t : (4 : O) ∣ x^2-1 := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a*(a+1),by rw [sub_eq_iff_eq_add.mp ha]; ring⟩
  let y := x^2
  let n := orderOf y
  have hp : 0 < n := (show IsOfFinOrder y from hx.pow).orderOf_pos
  have en : y^n = 1 := pow_orderOf_eq_one _
  by_contra ne
  change y ≠ 1 at ne
  have e : ∑ i ∈ range n, y^i = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    rw [geom_sum_mul,en,sub_self,zero_mul]
  have dy : (2 : O) ∣ y-1 := dvd_trans (⟨2,by ring⟩ : (2 : O) ∣ 4) t
  let J := Ideal.span {((2:ℕ) : O)}
  let q := Ideal.Quotient.mk J
  have eq : q y = 1 := by
    rw [← sub_eq_zero,← map_one q,← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr
    exact Ideal.mem_span_singleton.mpr (by simpa using dy)
  have ev : (2 : ℤ) ∣ (n:ℤ) := by
    apply integer_dvd_of_algebraic_dvd (by decide : 0 < 2)
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    have a := congrArg q e
    simpa [map_sum,eq] using a
  have lt : n/2 < orderOf y := Nat.div_lt_self hp (by decide)
  have sqr : (y^(n/2))^2 = 1 := by rw [← pow_mul,show n/2*2 = n by omega,en]
  have b : y^(n/2) = -1 := (sq_eq_one_iff.mp sqr).resolve_left
    (fun u => lt.not_ge (orderOf_le_of_pow_eq_one (by omega) u))
  have dv : (4 : O) ∣ y^(n/2)-1 := dvd_trans t
    ⟨∑ i ∈ range (n/2), y^i,by rw [mul_comm,geom_sum_mul]⟩
  rw [b] at dv
  have fl := integer_dvd_of_algebraic_dvd (by decide : 0 < 4) (m:=-2)
    (by norm_num at dv ⊢; simpa only [show (-1 : O)-1 = -2 by ring] using dv)
  norm_num at fl


theorem integral {z : ℂ} (hz : IsOfFinOrder z) : IsIntegral ℤ z := by
  apply IsIntegral.of_pow hz.orderOf_pos
  rw [pow_orderOf_eq_one]
  exact isIntegral_one

/-- In an odd-order group inversion pairs all the nonidentity terms.
If an odd integer times a root of unity is such a sum, the root is a sign. -/
theorem sign {G : Type*} [Group G] [Fintype G] (odd : Odd (Fintype.card G))
    (v : G → ℂ) (one : v 1 = 1) (inv : ∀ i, v i⁻¹ = v i) (int : ∀ i, IsIntegral ℤ (v i))
    {d : ℕ} (hd : Odd d) {z : ℂ} (hz : IsOfFinOrder z)
    (s : ∑ i, v i = d * z) : z^2 = 1 := by
  let x : O := ⟨z,integral hz⟩
  let w (i : G) : O := ⟨_,int i⟩
  have h : ∑ i, w i = d * x := by
    apply Subtype.ext
    change (O).val (∑ i, w i) = (O).val (d*x)
    rw [map_sum,map_mul,map_natCast]
    exact s
  have hx : IsOfFinOrder x := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨orderOf z,hz.orderOf_pos,?_⟩
    apply Subtype.ext
    change (O).val (x ^ orderOf z) = (O).val 1
    rw [map_pow,map_one]
    exact pow_orderOf_eq_one z
  suffices (2 : O) ∣ x-1 by
    have e := congrArg (O).val (square_one x hx this)
    rw [map_pow,map_one] at e
    exact e
  let J := Ideal.span {((2:ℕ) : O)}
  let : CharP (O ⧸ J) 2 := CharP.quotient O 2 two_not_unit
  let q := Ideal.Quotient.mk J
  have ne (i : G) (hi : i ≠ 1) : i⁻¹ ≠ i := by
    intro e
    have t : orderOf i ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact (congrArg (i * ·) e.symm).trans (mul_inv_cancel i))
    have a := Nat.dvd_gcd t orderOf_dvd_card
    rw [(Nat.coprime_two_left.mpr odd).gcd_eq_one] at a
    exact hi (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one a))
  have zero : ∑ i ∈ univ.erase (1:G), q (w i) = 0 := by
    refine sum_involution (fun i _ => i⁻¹) (fun i _ => ?_) (fun i a _ => ne i (mem_erase.mp a).1)
      (fun i a => mem_erase.mpr ⟨inv_ne_one.mpr (mem_erase.mp a).1,mem_univ _⟩)
      (fun i _ => inv_inv i)
    rw [show w i⁻¹ = w i from Subtype.ext (inv i),← two_mul,
      show (2 : O ⧸ J) = 0 by exact_mod_cast CharP.cast_eq_zero (O ⧸ J) 2,zero_mul]
  have e := congrArg q h
  have a : (d : O ⧸ J) = 1 := by
    obtain ⟨k,rfl⟩ := hd
    rw [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero (O ⧸ J) 2,zero_mul,zero_add,Nat.cast_one]
  rw [map_sum,← sum_erase_add _ _ (mem_univ (1:G)),zero,zero_add,
    show w 1 = 1 from Subtype.ext one,map_one,map_mul,map_natCast,a,one_mul] at e
  have b : ((2:ℕ) : O) ∣ x-1 := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    rw [map_sub,map_one,e]
    exact sub_self _
  simpa using b

end CatLib.TorsionParity
