/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Columns

/-! # Coordinates of central restrictions

In the exceptional category any central simple restricts with multiplicities
`(p,v,v,z,z,v+z,h)`. We recover the two rational modular characters and
the two quadratic columns as explicit functions of these coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

namespace Data
variable {L : Type*} [Fintype L] (d : Data L)

def v (i : L) := d.r i 1
def z (i : L) := d.r i 3
def h (i : L) := d.r i 6

theorem gram_int (i j : Fin 7) : ∑ b, (d.r b i : ℤ) * d.r b j = G i j := by
  exact_mod_cast d.gram i j

private theorem same (i j : Fin 7)
    (a : G i i = G i j) (b : G i i = G j j) (k : L) : d.r k i = d.r k j := by
  have eq : ∑ l, ((d.r l i : ℤ) - d.r l j)^2 = 0 := by
    simp only [sub_sq]
    simp only [sq, mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      d.gram_int,← a,← b]
    ring
  have step := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    sq_nonneg ((d.r l i : ℤ) - d.r l j)).mp eq k (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp step)

theorem two (k : L) : d.r k 2 = d.v k := d.same 2 1 rfl rfl k
theorem four (k : L) : d.r k 4 = d.z k := d.same 4 3 rfl rfl k

theorem five (k : L) : d.r k 5 = d.v k + d.z k := by
  have eq : ∑ l, ((d.r l 5 : ℤ) - (d.r l 1 + d.r l 3))^2 = 0 := by
    simp only [sub_sq,add_sq]
    simp only [sq, mul_add,mul_assoc,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum,d.gram_int]
    norm_num [G]
  have step := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    sq_nonneg ((d.r l 5 : ℤ) - (d.r l 1 + d.r l 3))).mp eq k (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp step)

def beta (i : L) : ℤ := (d.m i : ℤ) + d.v i - d.z i
def gamma (i : L) : ℤ := (d.m i : ℤ) + d.v i + 3 * d.z i - d.h i

def X (i : L) : ℤ := 30 * (d.m i : ℤ) - 15 * d.beta i - 6 * d.gamma i
def Y (i : L) : ℤ := 4 * (d.v i : ℤ) + 4 * d.beta i + 2 * d.gamma i - 10 * d.m i

theorem col0 (i : L) : 60 * d.S i (d.pick 0) =
    d.X i + d.Y i * (2 * (φ : ℂ) - 1) := by
  rw [d.column,Matrix.mul_apply]
  norm_num [Fin.sum_univ_succ,R,X,Y,beta,gamma,v,z,h,m,W,A,B]
  simp only [d.two,d.four,d.five,v,z,Nat.cast_add]
  ring

theorem col1 (i : L) : 60 * d.S i (d.pick 1) =
    d.X i - d.Y i * (2 * (φ : ℂ) - 1) := by
  rw [d.column,Matrix.mul_apply]
  norm_num [Fin.sum_univ_succ,R,X,Y,beta,gamma,v,z,h,m,W,A,B]
  simp only [d.two,d.four,d.five,v,z,Nat.cast_add]
  ring

theorem col2 (i : L) : 4 * d.S i (d.pick 2) = (d.beta i : ℂ) := by
  rw [d.column,Matrix.mul_apply]
  norm_num [Fin.sum_univ_succ,R,beta,v,z,m,W,A,B]
  simp only [d.two,d.four,v,z]
  ring

theorem col3 (i : L) : 5 * d.S i (d.pick 3) = (d.gamma i : ℂ) := by
  rw [d.column,Matrix.mul_apply]
  norm_num [Fin.sum_univ_succ,R,gamma,v,z,h,m,W,A,B]
  simp only [d.four,d.five,v,z,Nat.cast_add]
  ring

theorem m_sum (i : L) : ∑ j, d.S i (d.pick j) * (weights j : ℂ) = d.m i := by
  simp only [d.column,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc,← Finset.mul_sum,W_sum,R,m]

theorem q0 (i : L) (uq : d.q d.u = W 0 0) : d.S i (d.pick 0) = d.q i := by
  have e : d.eigen d.u = value 0 := by
    rw [eigen,uq,div_eq_iff (W_ne _),vacuum_value,m,d.unit]
    norm_num [weights]
  obtain ⟨j,h⟩ := d.support d.u (by rw [e]; exact value_ne _)
  have j0 := value_injective ((d.pick_value j).symm.trans (h ▸ e))
  rw [← j0,h,d.symm,q]

theorem q_formula (uq : d.q d.u = W 0 0) (i : L) :
    60 * d.q i = d.X i + d.Y i * (2 * (φ : ℂ) - 1) :=
  (congrArg (60 * ·) (d.q0 i uq).symm).trans (d.col0 i)

theorem beta_norm : ∑ i, d.beta i ^ 2 = 16 := by
  apply (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℂ)))
  have step (i) : ((d.beta i ^ 2 : ℤ) : ℂ) = 16 *
      (conj (d.S i (d.pick 2)) * d.S i (d.pick 2)) := by
    rw [Int.cast_pow,← d.col2]
    have e := congrArg conj (d.col2 i)
    rw [map_mul,map_ofNat,map_intCast,← d.col2] at e
    linear_combination -4 * d.S i (d.pick 2) * e
  norm_num [Int.cast_sum,step,← Finset.mul_sum,d.orth]

theorem gamma_norm : ∑ i, d.gamma i ^ 2 = 25 := by
  apply (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℂ)))
  have step (i) : ((d.gamma i ^ 2 : ℤ) : ℂ) = 25 *
      (conj (d.S i (d.pick 3)) * d.S i (d.pick 3)) := by
    rw [Int.cast_pow,← d.col3]
    have e := congrArg conj (d.col3 i)
    rw [map_mul,map_ofNat,map_intCast,← d.col3] at e
    linear_combination -5 * d.S i (d.pick 3) * e
  norm_num [Int.cast_sum,step,← Finset.mul_sum,d.orth]

theorem beta_gamma : ∑ i, d.beta i * d.gamma i = 0 := by
  apply (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℂ)))
  have step (i) : ((d.beta i * d.gamma i : ℤ) : ℂ) = 20 *
      (conj (d.S i (d.pick 2)) * d.S i (d.pick 3)) := by
    rw [Int.cast_mul,← d.col2,← d.col3]
    have e := congrArg conj (d.col2 i)
    rw [map_mul,map_ofNat,map_intCast,← d.col2] at e
    linear_combination -5 * d.S i (d.pick 3) * e
  norm_num [Int.cast_sum,step,← Finset.mul_sum,d.orth,d.pick_injective.eq_iff]

end Data
end Palcoux
end CatLib.MoritaClassification
