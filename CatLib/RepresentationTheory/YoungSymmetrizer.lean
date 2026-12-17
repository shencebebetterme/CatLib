/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:25:02 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungCollision
public import CatLib.RepresentationTheory.RectangularSpecht

/-! # Young symmetrizers of arbitrary shape

We use the same convention as for rectangles. Column alternation follows
row symmetrization. A mixed sandwich vanishes if the source has no larger
column weight than the target and the shapes differ.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra
open Classical
variable (k : Type*) [Field k] {n : ℕ} {p q : Nat.Partition n}
local notation "G" => Perm (Fin n)
local notation "j" => MonoidAlgebra.of k (G)

def sign (g : G) : k := ((Perm.sign g).val : ℤ)

theorem sign_mul (g h : G) : sign k (g*h) = sign k g * sign k h := by simp [sign]

namespace Tableau
variable (T : Tableau p) (U : Tableau q)

def rowSum : k[G] := ∑ r : T.rows, (j) r.val

def columnSum : k[G] := ∑ c : T.columns, sign k c.val • (j) c.val

/-- The unnormalized Young symmetrizer. -/
def young : k[G] := T.columnSum k * T.rowSum k

theorem rowSum_mul (r : T.rows) : T.rowSum k * (j) r.val = T.rowSum k := by
  rw [rowSum, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight r) _ _ fun a => (map_mul (j) a.val r.val).symm

theorem mul_columnSum (c : T.columns) :
    (j) c.val * T.columnSum k = sign k c.val • T.columnSum k := by
  rw [columnSum, Finset.mul_sum, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft c)
  intro a
  change (j) c.val * (sign k a.val • (j) a.val) =
    sign k c.val • sign k (c.val * a.val) • (j) (c.val * a.val)
  rw [mul_smul_comm, ← map_mul, smul_smul]
  have e : sign k c.val * sign k (c.val * a.val) = sign k a.val := by
    have h : sign k c.val⁻¹ = sign k c.val := by rw [sign, Perm.sign_inv, sign]
    rw [← h, ← sign_mul, inv_mul_cancel_left]
  rw [e]

theorem young_coefficient : (T.young k).coeff 1 = 1 := by
  unfold young columnSum rowSum
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, ← map_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply]
  have e (c : T.columns) (r : T.rows) :
      ((j) (c.val * r.val)).coeff 1 = if c = 1 ∧ r = 1 then 1 else 0 := by
    change (Finsupp.single (c.val * r.val) (1 : k)) 1 = _
    simp only [Finsupp.single_apply, T.unique_product]
  simp only [e]
  simp [ite_and, sign]

theorem young_ne_zero : T.young k ≠ 0 := by
  intro h
  have e := T.young_coefficient k
  rw [h] at e
  exact zero_ne_one e

variable [CharZero k]

theorem collision_vanish (g : G) (h : ¬ Function.Injective (T.intermediate U g)) :
    T.rowSum k * (j) g * U.columnSum k = 0 := by
  obtain ⟨r,c,eq,neg⟩ := T.collision U g h
  let v := T.rowSum k * (j) g * U.columnSum k
  have hs : sign k c.val = -1 := by simp [sign,neg]
  have hz : v = (-1 : k) • v := by
    calc
      v = T.rowSum k * (j) (r.val * g) * U.columnSum k := by
        rw [map_mul, ← mul_assoc, rowSum_mul]
      _ = (-1 : k) • v := by
        rw [eq, map_mul, mul_assoc, mul_assoc, mul_columnSum, hs, mul_smul_comm,
          mul_smul_comm, ← mul_assoc]
  have hv : v = -v := by simpa using hz
  have hzero : (2 : k) • v = 0 := by rw [two_smul, ← sub_neg_eq_add, ← hv, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left two_ne_zero

theorem sandwich_zero (g : G) (h : ¬ Function.Injective (T.intermediate U g)) :
    T.young k * (j) g * U.young k = 0 := by
  rw [young, young, mul_assoc (T.columnSum k) (T.rowSum k), mul_assoc (T.columnSum k),
    ← mul_assoc _ (U.columnSum k), T.collision_vanish k U g h, zero_mul, mul_zero]

/-- If the resulting cells are distinct they give a tableau in the same
diagram, so the sandwich is a scalar multiple of the square. -/
theorem sandwich (g : G) :
    ∃ c : k, T.young k * (j) g * T.young k = c • (T.young k * T.young k) := by
  by_cases h : Function.Injective (T.intermediate T g)
  · obtain ⟨r,c,rfl⟩ := T.factor g h
    refine ⟨sign k c.val,?_⟩
    rw [young,map_mul,mul_assoc (T.columnSum k) (T.rowSum k),← mul_assoc (T.rowSum k),rowSum_mul]
    simp only [mul_assoc]
    rw [← mul_assoc ((j) c.val),mul_columnSum]
    simp only [smul_mul_assoc,mul_smul_comm]
  · exact ⟨0,by rw [zero_smul,T.sandwich_zero k T g h]⟩

theorem sandwich_linear (a : k[G]) :
    ∃ c : k, T.young k * a * T.young k = c • (T.young k * T.young k) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    exact ⟨c+d,by rw [mul_add,add_mul,hc,hd,add_smul]⟩
  | single g b =>
    obtain ⟨c,hc⟩ := T.sandwich k g
    refine ⟨b*c,?_⟩
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,
      mul_smul_comm,smul_mul_assoc,hc,smul_smul]

theorem triangular (ne : p ≠ q) (w : U.weight ≤ T.weight) (a : k[G]) :
    T.young k * a * U.young k = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,add_mul,hx,hy,add_zero]
  | single g b =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,mul_smul_comm,
      smul_mul_assoc,T.sandwich_zero k U g (T.collision_of_ne U g ne w),smul_zero]

end Tableau
end CatLib.Specht
