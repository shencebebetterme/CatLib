/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:26:45 +08:00
-/
module

public import CatLib.FusionRing.RankFive.Regular

/-! # Commutativity of the two integral orders of rank five

In a noncommutative order the regular trace would be five times the
unit coefficient. Modulo two, traces of integral matrices are invariant
under squaring, so there could be no self-dual nonunit label. With two
dual pairs the commutator of one pair has equal coefficients on the
other pair and must vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical

/-- The two off-diagonal terms of each unordered pair cancel modulo two. -/
theorem even_trace_square_sub_trace {I : Type*} [Fintype I] (M : Matrix I I ℤ) :
    Even ((M * M).trace - M.trace) := by
  let e := Fintype.equivFin I
  let t (i j : I) := if e i < e j then M i j * M j i else 0
  have term (i j : I) :
      M i j * M j i = (if i = j then M i i ^ 2 else 0) + t i j + t j i := by
    rcases lt_trichotomy (e i) (e j) with h | h | h
    · simp [t,h,not_lt.mpr h.le,show i ≠ j from fun a => h.ne (congrArg e a)]
    · obtain rfl := e.injective h; simp [t,sq]
    · simp [t,h,not_lt.mpr h.le,show i ≠ j from fun a => h.ne' (congrArg e a),mul_comm]
  have diag : Even (∑ i, (M i i ^ 2 - M i i)) := by
    apply even_sum
    intro i _
    simpa [mul_sub,sq] using Int.even_mul_pred_self (M i i)
  let T := ∑ i, ∑ j, t i j
  have eq : (M * M).trace - M.trace =
      (∑ i, (M i i ^ 2 - M i i)) + (T + T) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,term,sum_add_distrib,
      sum_ite_eq,mem_univ,ite_true,sum_sub_distrib]
    rw [show (∑ i, ∑ j, t j i) = T from sum_comm]
    unfold T
    abel
  rw [eq]
  exact diag.add ⟨_,rfl⟩

namespace IntegralTraceBasis
variable {I A : Type*} [Ring A] [Fintype I] (B : IntegralTraceBasis I A)
local notation "b" => B.basis
local notation "u" => B.unit
local notation "s" => B.dual

variable (rank : Fintype.card I = 5) (zero : ∀ i, i ≠ B.unit → B.regularTrace (B.basis i) = 0)

include rank zero in
theorem regularTrace_eq (x : A) : B.regularTrace x = 5 * B.basis.repr x u := by
  have h : B.regularTrace = (5 : ℤ) • B.basis.coord u := by
    apply B.basis.ext
    intro i
    by_cases hi : i = u
    · subst i
      rw [LinearMap.smul_apply,Module.Basis.coord_apply,B.basis.repr_self_apply]
      simp [B.one,B.regularTrace_one,rank]
    simp [zero i hi,Module.Basis.coord_apply,hi]
  rw [h,LinearMap.smul_apply,smul_eq_mul,Module.Basis.coord_apply]

include rank zero in
theorem moved {i : I} (hi : i ≠ u) : s i ≠ i := by
  intro eq
  have h : Even (B.regularTrace (b i * b i) - B.regularTrace (b i)) := by
    change Even ((Algebra.leftMulMatrix B.basis (b i * b i)).trace - _)
    rw [map_mul]
    exact even_trace_square_sub_trace _
  have e := B.pair i i
  rw [eq,ite_eq_left rfl] at e
  rw [zero i hi,B.regularTrace_eq rank zero,e] at h
  obtain ⟨z,hz⟩ := h
  omega

/-- A rank-five integral order with a dual basis, dual-invariant adjoint
products and a strictly positive character is commutative. -/
theorem commutative (χ : A →+* ℂ) (pos : ∀ i, 0 < (χ (b i)).re)
    (dual : ∀ i, χ (b (s i)) = χ (b i))
    (rev : ∀ i j, B.basis.repr (b i * b (s i)) (s j) = B.basis.repr (b i * b (s i)) j)
    (hr : Fintype.card I = 5) : IsMulCommutative A := by
  by_contra bad
  have nz (i : I) : χ (b i) ≠ 0 :=
    fun e => (pos i).ne' (congrArg Complex.re e)
  choose d hd using B.integral χ nz hr bad
  have dp (i : I) : 0 < d i := by
    have h := pos i
    rw [← hd,Complex.intCast_re] at h
    exact_mod_cast h
  have none := B.trace_zero χ dual d hd nz hr bad dp
  have move {i : I} (hi : i ≠ u) : s i ≠ i := B.moved hr none hi
  obtain ⟨i,hi⟩ : (univ.erase u).Nonempty :=
    card_pos.mp (by simp [hr])
  have iu := (mem_erase.mp hi).1
  have si : s i ≠ u := fun e => iu (B.invol.injective (e.trans B.dual_unit.symm))
  have hole : (univ \ {u,s i,i} : Finset I).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hr]
    simp [si.symm,iu.symm,move iu]
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ \ {u,s i,i} : Finset I).card by omega)
  have jh := hj
  simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and,not_or] at jh
  have js := move jh.1
  have both : univ \ {u,s i,s (s i)} = {j,s j} := by
    rw [B.invol]
    symm
    apply eq_of_subset_of_card_le
    · apply insert_subset hj
      apply singleton_subset_iff.mpr
      have ju : s j ≠ u := fun h => jh.1 (B.invol.injective (h.trans B.dual_unit.symm))
      have ji : s j ≠ i := fun h => jh.2.1 (B.invol.injective (h.trans (B.invol i).symm))
      simp [ju,ji,B.invol.injective.ne jh.2.2]
    · simp [hole,js.symm]
  have non := B.nowhere_commute χ nz hr bad iu si (move iu).symm
  have h : B.basis.repr (B.bracket i (s i)) (s j) =
      B.basis.repr (B.bracket i (s i)) j := by
    have t := rev (s i) j
    rw [B.invol] at t
    rw [bracket,map_sub,Finsupp.sub_apply,Finsupp.sub_apply,rev,t]
  have eq := B.kill χ i (s i)
  rw [B.expansion js.symm both,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,
    dual,h,← two_mul] at eq
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by norm_num))).resolve_right (nz j)
  apply non
  rw [B.expansion js.symm both,h,Int.cast_eq_zero.mp z,zero_smul,zero_smul,add_zero]

end IntegralTraceBasis
end CatLib
