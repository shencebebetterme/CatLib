/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:50:27 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Bounds

/-! # Exact dot products by a single digit of a product -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/- Each coordinate uses a digit in base 2^36. The bounds below ensure that
neither lower digits nor the selected digit can cause a carry. -/
def radix : ℕ := 68719476736
def offset (i : Index) := radix^(23-i.val)
def part (r : ℕ) (i : Index) := r / offset i % radix
def digit (x r : ℕ) := x*r / radix^23 % radix
def pack (d : Index → ℕ) := ∑ i, d i * radix^i.val

def Narrow (r : ℕ) := ∀ i : Index,
  128 * (r % offset i) < offset i ∧ 128 * part r i < radix

instance (r : ℕ) : Decidable (Narrow r) := by unfold Narrow; infer_instance

theorem digit_pack (r : ℕ) (h : Narrow r) (d : Index → ℕ) (small : ∀ i, d i ≤ 4) :
    digit (pack d) r = ∑ i, d i * part r i := by
  let lo (i : Index) := d i * radix^i.val * (r % offset i)
  let hi (i : Index) := d i * (r / offset i / radix)
  have pos : 0 < radix := by decide
  have off (i : Index) : radix^i.val * offset i = radix^23 := by
    rw [offset,← pow_add,Nat.add_sub_of_le (show i.val ≤ 23 by omega)]
  have aux (i : Index) : d i * radix^i.val * r =
      lo i + radix^23 * (d i * part r i + radix * hi i) := by
    unfold lo hi part
    rw [← off i]
    have t : r = r % offset i + offset i *
        ((r / offset i) % radix + radix * (r / offset i / radix)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div]
    conv => lhs; rw [t]
    ring
  have limit (f : Index → ℕ) (b : ℕ) (l : ∀ i, 32*f i < b) : ∑ i, f i < b := by
    have u := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => l i)
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at u
    omega
  have low : ∑ i, lo i < radix^23 := by
    apply limit
    intro i
    unfold lo
    rw [show 32*(d i*radix^i.val*(r % offset i)) =
      radix^i.val * (32*d i*(r % offset i)) by ring,← off i]
    exact mul_lt_mul_of_pos_left ((Nat.mul_le_mul_right _ (show 32*d i ≤ 128 by
      have := small i; omega)).trans_lt (h i).1) (by positivity)
  have mid : ∑ i, d i * part r i < radix := by
    apply limit
    intro i
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 32*d i ≤ 128 by have := small i; omega)).trans_lt (h i).2
  rw [digit,pack,sum_mul]
  simp only [aux,sum_add_distrib,← mul_sum]
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt low,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt mid]

structure Line where
  pos : ℕ
  neg : ℕ
  left : ℕ
  right : ℕ

namespace Line
variable (r : Line)

def coeff (i : Index) : ℤ := (part r.pos i : ℤ) - part r.neg i
def Valid := Narrow r.pos ∧ Narrow r.neg ∧
  (r.left : ℤ) - r.right = -2 * ∑ i, r.coeff i

instance : Decidable r.Valid := by unfold Valid; infer_instance

def up (x : ℕ) := digit x r.pos + r.left
def down (x : ℕ) := digit x r.neg + r.right
def mag (x : ℕ) := (r.up x - r.down x) + (r.down x - r.up x)

def dot (a : Index → ℤ) := ∑ i, a i * r.coeff i

theorem exact_dot (h : r.Valid) {d : Index → ℕ} (small : ∀ i, d i ≤ 4) :
    (r.up (pack d) : ℤ) - r.down (pack d) = r.dot (fun i => (d i:ℤ)-2) := by
  rw [up,down,digit_pack _ h.1 _ small,digit_pack _ h.2.1 _ small]
  push_cast
  have eq := h.2.2
  simp only [dot,coeff,sub_mul,mul_sub,sum_sub_distrib,← mul_sum] at eq ⊢
  linarith

theorem sq_mag (h : r.Valid) {d : Index → ℕ} (small : ∀ i, d i ≤ 4) :
    (r.mag (pack d) : ℤ)^2 = (r.dot (fun i => (d i:ℤ)-2))^2 := by
  rw [← r.exact_dot h small,mag,sq_eq_sq_iff_eq_or_eq_neg]
  omega

end Line

end CatLib.CyclotomicMean.Lattice
