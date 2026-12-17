/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:25:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExampleDimensions

public import CatLib.FusionRing.Table.BasedRing

/-! # The powers of X and their products with the dual -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ}

/-- Insert a copy of V in each marked position. -/
def standard (s : Finset (Fin n)) : Word n := fun i => if i ∈ s then 1 else 0

/-- First k positions in the cyclic order starting at 0. -/
def initial (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < k

@[simp] theorem mem_initial (k : ℕ) (i : Fin n) : i ∈ initial n k ↔ i.val < k := by
  simp [initial]

@[simp] theorem initial_self (n : ℕ) : initial n n = Finset.univ := by
  ext i
  simp

theorem initial_card (k : ℕ) (h : k ≤ n) : (initial n k).card = k := by
  rcases h.eq_or_lt with rfl|hl
  · simp
  · rw [show initial n k = Finset.Iio (⟨k,hl⟩ : Fin n) by
      ext i
      rw [Finset.mem_Iio,mem_initial]
      rfl,Fin.card_Iio]

open Fin.NatCast
variable [NeZero n]

def X (n : ℕ) [NeZero n] : Label n := (1,standard {0})

def powerLabel (n : ℕ) [NeZero n] (k : ℕ) : Label n := (k,standard (initial n k))

theorem initial_one (n : ℕ) [NeZero n] : initial n 1 = {0} := by
  ext i
  rw [mem_initial,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]
  omega

@[simp] theorem power_zero : powerLabel n 0 = unit n := by
  simp [powerLabel,unit,initial]
  rfl

@[simp] theorem power_one : powerLabel n 1 = X n := by simp [powerLabel,X,initial_one]

theorem shift_first (g : Fin n) : shift g (standard {0}) = standard {g} := by
  funext i
  change standard {0} (i-g) = _
  simp [standard,sub_eq_zero]

theorem dual_X : dual (X n) = (-1,standard {-1}) := by
  simp only [dual,X,shift_first]

theorem succ_coeff (k : ℕ) (hk : k < n) (z : Label n) :
    coeff (powerLabel n k) (X n) z = if powerLabel n (k+1) = z then 1 else 0 := by
  have e (i : Fin n) :
      localCoeff (standard (initial n k) i) (standard {(k : Fin n)} i) (z.2 i) =
      if standard (initial n (k+1)) i = z.2 i then 1 else 0 := by
    have hmem : i ∈ ({(k : Fin n)} : Finset (Fin n)) ↔ i.val = k := by
      rw [Finset.mem_singleton,Fin.ext_iff,Fin.val_natCast,Nat.mod_eq_of_lt hk]
    simp only [standard,mem_initial,hmem]
    by_cases h : i.val = k
    · simp [h,local_laws.leftUnit]
    · rw [ite_eq_right h,local_laws.rightUnit]
      simp only [show (i.val < k+1) ↔ (i.val < k) by omega]
  simp only [coeff,powerLabel,X,shift_first,product,e,prod_pred,Nat.cast_add,Nat.cast_one,
    ← ite_and,Prod.ext_iff,← funext_iff]

/-- The simples in the neutral component with no support outside s. -/
def sector (s : Finset (Fin n)) := cube 0 s 0

theorem sector_mass (s : Finset (Fin n)) : mass (sector s) = 6 ^ s.card := by
  simp [sector,cube_mass,RepS3.degree]

theorem square_coeff (g : Fin n) (s : Finset (Fin n)) (z : Label n) :
    coeff (g,standard s) (dual (g,standard s)) z = if z ∈ sector s then 1 else 0 := by
  have e (i : Fin n) :
      localCoeff (standard s i) (standard s i) (z.2 i) =
      if i ∉ s → z.2 i = (0 : Word n) i then 1 else 0 := by
    by_cases h : i ∈ s
    · simp [standard,h,standard_square]
    · simp [standard,h,local_laws.leftUnit,eq_comm]
  simp only [coeff,dual,add_neg_cancel,← shift_add,shift_zero,product,e,prod_pred,← ite_and,
    sector,cube,Set.mem_ofPred_eq,eq_comm (a := z.1)]
  split_ifs <;> rfl

variable {r : ℕ} (e : Fin r ≃ Label n)

def basis (x : Label n) := (laws e).basis (e.symm x)

theorem basis_mul (x y z : Label n) :
    (laws e).basis.repr (basis e x * basis e y) (e.symm z) = (coeff x y z : ℤ) := by
  simp only [basis,(laws e).basis_mul_coeff,table,Equiv.apply_symm_apply]

/-- The k-th power in CatLib's integral based ring is a single simple for k ≤ n. -/
theorem basis_pow (k : ℕ) (hk : k ≤ n) : basis e (X n) ^ k = basis e (powerLabel n k) := by
  induction k with
  | zero => rw [pow_zero,power_zero]; exact (laws e).basis_unit.symm
  | succ k ih =>
    rw [pow_succ,ih (by omega)]
    apply (laws e).basis.repr.injective
    ext i
    obtain ⟨z,rfl⟩ := e.symm.surjective i
    rw [basis_mul,succ_coeff _ (by omega)]
    simp [basis,Finsupp.single_apply]

theorem basis_dual (x : Label n) :
    (laws e).transposeAnti (basis e x) = MulOpposite.op (basis e (dual x)) := by
  apply MulOpposite.unop_injective
  apply Subtype.ext
  change (basis e x).val.transpose = (basis e (dual x)).val
  simp only [basis,(laws e).basis_val,← (laws e).regular_dual,Equiv.apply_symm_apply]

theorem basis_dual_pow (k : ℕ) (hk : k ≤ n) :
    basis e (dual (X n)) ^ k = basis e (dual (powerLabel n k)) := by
  have h := congrArg (laws e).transposeAnti (basis_pow e k hk)
  rw [map_pow,basis_dual,basis_dual,← MulOpposite.op_pow] at h
  exact MulOpposite.op_injective h

theorem W_coeff (k : ℕ) (hk : k ≤ n) (z : Label n) :
    (laws e).basis.repr (basis e (X n)^k * basis e (dual (X n))^k) (e.symm z) =
      if z ∈ sector (initial n k) then 1 else 0 := by
  rw [basis_pow e k hk,basis_dual_pow e k hk,basis_mul,powerLabel,square_coeff]
  simp

end CatLib.Frobenius.CyclicExample
