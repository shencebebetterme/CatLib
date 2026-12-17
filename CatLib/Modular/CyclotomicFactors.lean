/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:13:03 +08:00
-/
module

public import CatLib.Modular.CyclotomicCheck

/-! # Removing powers and binomial factors from Laurent identities

Coefficient lists may have trailing zeros. Equality is checked by
subtracting the lists and testing that every coefficient vanishes.
-/

@[expose] public section
namespace CatLib.CyclotomicCheck

def diff (p t : Coeff) : Coeff := plus p (t.map (-·))
def shift (a : ℕ) (p : Coeff) : Coeff := List.replicate a 0 ++ p
def mono (a : ℕ) : Coeff := shift a [1]

def bins : List ℕ → Coeff → Coeff
  | [], p => p
  | a::as, p => bins as (diff (shift a p) p)

def same (p t : Coeff) : Bool := (diff p t).all (· == 0)

noncomputable section
variable (q : ℂ)

def factors (ns : List ℕ) := (ns.map (fun n => q^n - 1)).prod

theorem factors_ne {N : ℕ} (h : IsPrimitiveRoot q N) {ns : List ℕ}
    (hm : ∀ m ∈ ns, 0 < m ∧ m < N) : factors q ns ≠ 0 := by
  induction ns with
  | nil => simp [factors]
  | cons x xs ih =>
    have hp := hm x (by simp)
    exact mul_ne_zero (sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt hp.1.ne' hp.2))
      (ih fun m h => hm m (List.mem_cons_of_mem _ h))

theorem ev_diff (p t : Coeff) : ev q (diff p t) = ev q p - ev q t := by
  rw [diff,ev_plus,ev_neg,sub_eq_add_neg]

theorem ev_shift (n : ℕ) (p : Coeff) : ev q (shift n p) = q^n * ev q p := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [show shift (n+1) p = 0 :: shift n p by simp [shift,List.replicate_succ],
      ev,ih,pow_succ',Int.cast_zero,zero_add,mul_assoc]

theorem ev_mono (n : ℕ) : ev q (mono n) = q^n := by
  simp [mono,ev_shift,ev]

theorem ev_bins (ns : List ℕ) (p : Coeff) : ev q (bins ns p) = factors q ns * ev q p := by
  induction ns generalizing p with
  | nil => simp [bins,factors]
  | cons n ns ih =>
    rw [bins,ih,ev_diff,ev_shift]
    change _ = ((q^n-1) * factors q ns) * ev q p
    ring

theorem ev_same {p t : Coeff} (h : same p t = true) : ev q p = ev q t := by
  rw [← sub_eq_zero,← ev_diff]
  unfold same at h
  generalize diff p t = a at *
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [ev,h.1,ih h.2]

theorem factor_ne {N : ℕ} {q : ℂ} (hp : 0 < N) (h : IsPrimitiveRoot q N)
    (s : ℤ) (e : ℕ) (ns ds : List ℕ) (p t : Coeff) (ht : ev q t ≠ 0)
    (hs : s ≠ 0) (hm : ∀ m ∈ ns, 0 < m ∧ m < N)
    (he : same (bins ds p) (shift e (bins ns (t.map (s * ·)))) = true) : ev q p ≠ 0 := by
  have eq := ev_same q he
  rw [ev_bins,ev_shift,ev_bins,ev_scale] at eq
  intro hz
  rw [hz,mul_zero] at eq
  exact (mul_ne_zero (pow_ne_zero e (h.ne_zero hp.ne')) (mul_ne_zero (factors_ne q h hm)
    (mul_ne_zero (Int.cast_ne_zero.mpr hs) ht))) eq.symm

end
end CatLib.CyclotomicCheck
