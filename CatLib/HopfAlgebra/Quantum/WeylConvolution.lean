/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:44:47 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylStraightening

/-! # Convolution after a change of order

In a reflection sum multiplied by a divided power of order `n`, the
Gaussian factor has upper index equal to one of the two orders of the
pair. Straightening and summing over the offsets removes this factor.
This calculation uses finite support and allows vanishing coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable (X : WeightModule D) (i : ι)

/-- A simultaneous bound on both families of divided powers. -/
def cap : ℕ := (X.p.integrable i).choose

theorem block_vanish (s : Half) (d : ℤ) {t : ℕ} (ht : cap X i < t) (x : X.obj.V) :
    block X i s d t x = 0 := by
  rw [block.eq_def]
  split
  · cases s <;> simp [(X.p.integrable i).choose_spec t ht .pos]
  · rfl

local notation "q" => (D.param i)
local notation "c" => (-weight (D.param i) (-1))

/-- Insert a Gaussian factor of order `n`. The upper index is the
raising order when `w=0` and the lowering order when `w=d`. -/
def weighted (s : Half) (d : ℤ) (n : ℕ) (w : ℤ) (x : X.obj.V) : X.obj.V :=
  ∑ t ∈ range (cap X i+n+1),
    (c^t * quantumChoose q (w+t).toNat n) • block X i s d t x

/-- The common sum remaining after the convolution. -/
def translated (s : Half) (d : ℤ) (n : ℕ) (x : X.obj.V) : X.obj.V :=
  ∑ t ∈ range (cap X i+1), (c^t * weight q (-(t : ℤ))^n) • block X i s d t x

variable {X i} {x : X.obj.V} {a : ι → ℤ}

theorem operator_sum (hx : X.IntegralWeight a x) (i : ι) (s : Half)
    {N : ℕ} (hN : cap X i ≤ N) :
    operator X i x = ∑ t ∈ range (N+1), (-weight (D.param i) (-1))^t • block X i s (a i) t x := by
  have h (t : ℕ) (ht : N < t) : X.obj.ρ (dp D .pos i t) x = 0 := by
    rw [(X.p.integrable i).choose_spec t (lt_of_le_of_lt hN ht) .pos, LinearMap.zero_apply]
  rw [apply_of_proj i hx.proj h, partialSum, LinearMap.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  have e : block X i s (a i) t x = block X i .pos (a i) t x := by
    cases s
    · rfl
    · exact (block_eq hx i t).symm
  rw [e, block.eq_def, term]
  split
  · rfl
  · rw [smul_zero]; rfl

theorem shift_sum {A : Type} [AddCommMonoid A] (N n j : ℕ) (hj : j ≤ n) (f : ℕ → A)
    (hf : ∀ u > N, f u = 0) :
    ∑ t ∈ range (N+n+1), (if j ≤ t then f (t-j) else 0) =
      ∑ u ∈ range (N+1), f u := by
  rw [show N+n+1 = j + (N+n+1-j) by omega, sum_range_add,
    sum_eq_zero (fun t ht => ite_eq_right (not_le_of_gt (mem_range.mp ht))), zero_add]
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  symm
  refine sum_subset (range_mono (by omega)) fun u _ hu => ?_
  exact hf u (by rw [mem_range] at hu; omega)

private theorem scalar_sum (v : kˣ) (w : ℤ) (n u : ℕ) (h : 0 ≤ w+u) :
    ∑ j ∈ range (n+1),
      ((-weight v (-1))^(u+j) * quantumChoose v (w+((u+j : ℕ) : ℤ)).toNat n *
        quantumChoose v n j) =
      (-weight v (-1-w))^n * ((-weight v (-1))^u * weight v (-(u : ℤ))^n) := by
  calc
    _ = (-weight v (-1))^u *
        ∑ j ∈ range (n+1), quantumChoose v n j *
        ((-weight v (-1))^j * quantumChoose v ((w+u).toNat+j) n) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (w+((u+j : ℕ) : ℤ)).toNat = (w+u).toNat+j by omega, pow_add]
      ring
    _ = _ := by
      rw [weyl_convolution, Int.toNat_of_nonneg h, show -1-(w+(u : ℤ)) = -1-w + -u by omega,
        weight_add, ← neg_mul, mul_pow]
      ring

/-- Changing the order evaluates the Gaussian convolution by a unit. -/
theorem weighted_eq (hx : X.IntegralWeight a x) (s : Half) (d : ℤ) (n : ℕ)
    (hd : d = match s with | .pos => a i + n | .neg => a i - n)
    (w : ℤ) (hw : w = 0 ∨ w = d) :
    weighted X i s d n w x = (-weight q (-1-w))^n • translated X i (flip s) d n x := by
  let f (t : ℕ) := c^t * quantumChoose q (w+t).toNat n
  let g (j u : ℕ) := (f (u+j) * quantumChoose q n j) • block X i (flip s) d u x
  calc
    _ = ∑ t ∈ range (cap X i+n+1), ∑ j ∈ range (n+1),
        (if j ≤ t then g j (t-j) else 0) := by
      unfold weighted
      refine sum_congr rfl fun t _ => ?_
      rw [straighten hx s d n t hd, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      split
      · unfold g
        rw [Nat.sub_add_cancel ‹j ≤ t›, smul_smul]
      · rw [smul_zero]
    _ = ∑ j ∈ range (n+1), ∑ u ∈ range (cap X i+1), g j u := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => shift_sum _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj)) _ ?_
      intro u hu
      unfold g
      rw [block_vanish X i _ _ hu, smul_zero]
    _ = _ := by
      rw [sum_comm, translated, smul_sum]
      refine sum_congr rfl fun u _ => ?_
      unfold g f
      rw [← sum_smul, smul_smul]
      by_cases he : 0 ≤ w+u
      · rw [scalar_sum q w n u he]
      · have hd' : d+u < 0 := by omega
        rw [block.eq_def, ite_eq_right (not_le.mpr hd'), smul_zero, smul_zero]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
