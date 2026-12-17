/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:15:02 +08:00
-/
module

public import CatLib.Modular.WZW.TypeCLetter
public import CatLib.Modular.WZW.CartanFactor
public import Mathlib.Order.Interval.Finset.Fin

/-! # Distinct vector eigenvalues in the symplectic alcove

The letter positions are strictly decreasing positive integers below
the shifted level. For the fundamental labels this list is obtained
from (n+1,…,1) by deleting a single position.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
local notation "T" => C n hn
local notation "L" => Fin n → ℤ
local notation "κ" => shiftedLevel (T) k

private def pair (x : L) : (L) →+ ℝ where
  toFun y := (T).levelForm.form ((T).dynkinCoordinates.symm x) ((T).dynkinCoordinates.symm y)
  map_zero' := by
    have he := (T).lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

private theorem pair_cartan (x : L) (i : Fin n) :
    pair hn x ((T).cartan i) = ((T).corootScale i : ℝ)⁻¹ * x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]

private theorem pair_eps (x : L) (j : Fin n) :
    2 * pair hn x (eps j) = ∑ i with j ≤ i, (x i : ℝ) := by
  suffices ∀ m : ℕ, ∀ j : Fin n, n ≤ j.val + m →
      2 * pair hn x (eps j) = ∑ i with j ≤ i, (x i : ℝ) from this n j (by omega)
  intro m
  induction m with
  | zero => intro j h; omega
  | succ m ih =>
    intro j h
    by_cases he : j.val + 1 = n
    · have e : univ.filter (fun i => j ≤ i) = {j} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        omega
      rw [e, sum_singleton, two_mul, ← map_add, eps_last hn _ he, pair_cartan]
      simp [corootScale, d, lacing, he]
    let l : Fin n := ⟨j.val+1,by omega⟩
    have hl : j.val+1 = l.val := rfl
    have e : univ.filter (fun i => j ≤ i) = insert j (univ.filter fun i => l ≤ i) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      omega
    have hh : ((T).corootScale j : ℝ) = 2 := by norm_num [corootScale,d,lacing,he]
    rw [e, sum_insert (by simp; omega), ← eps_step hn _ _ hl, map_add, mul_add, pair_cartan,
      hh, ih l (by omega)]
    ring

/-- The nonnegative exponent of a vector letter. -/
theorem letter_eq (a : Fin n → ℕ) (j : Fin n) :
    letter hn k a j = v hn k ^ position a j := by
  let x : L := fun i => (a i : ℤ) + 1
  have he : (position a j : ℝ) = 2 * pair hn x (eps j) := by
    rw [pair_eps]
    simp [position,x]
  have he' := congrArg Complex.ofReal he
  change Complex.exp ((pair hn x (eps j) / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [v, ← Complex.exp_nat_mul]
  congr 1
  push_cast at he' ⊢
  rw [he', ← div_div]
  ring

theorem position_eq (a : Fin n → ℕ) (j : Fin n) :
    position a j = (∑ i with j ≤ i, a i) + (n-j.val) := by
  have e : univ.filter (fun i => j ≤ i) = Ici j := by ext i; simp
  rw [position, sum_add_distrib, sum_const, smul_eq_mul, mul_one, e, Fin.card_Ici]

theorem position_exterior {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (hr : r ≤ n) (j : Fin n) :
    position (exterior hn hk r).val j = n - j.val + if j.val < r then 1 else 0 := by
  rw [position_eq, add_comm]
  congr 1
  by_cases h : r = 0
  · simp [exterior,exteriorLabel,h]
  let i : Fin n := ⟨r-1,by omega⟩
  have e : (exterior hn hk r).val = Pi.single i 1 := by
    ext l
    simp only [exterior,exteriorLabel,Pi.single_apply,Fin.ext_iff,i]
    split_ifs <;> omega
  rw [e]
  simp only [Pi.single_apply,sum_ite_eq',mem_filter,mem_univ,true_and]
  have hh : j ≤ i ↔ j.val < r := by simp only [Fin.le_def,i]; omega
  exact if_congr hh rfl rfl

theorem position_strict (a : Fin n → ℕ) : StrictAnti (position a) := by
  intro i j hij
  rw [position_eq, position_eq]
  apply Nat.add_lt_add_of_le_of_lt _ (by omega)
  refine sum_le_sum_of_subset ?_
  intro l h
  exact mem_filter.mpr ⟨mem_univ _,hij.le.trans (mem_filter.mp h).2⟩

theorem position_pos (a : Fin n → ℕ) (j : Fin n) : 0 < position a j := by
  rw [position_eq]
  omega

theorem position_bound (a : Weight (T) k) (j : Fin n) : position a.val j < κ := by
  have h : (∑ i : Fin n, a.val i) ≤ k := by simpa [level,comark] using a.property
  rw [position_eq, shiftedLevel, dualCoxeter_C]
  have e : (∑ i with j ≤ i, a.val i) ≤ k := (sum_le_sum_of_subset (filter_subset _ _)).trans h
  exact lt_of_le_of_lt (Nat.add_le_add e (Nat.sub_le n j.val)) (by omega)

theorem letter_injective (a : Weight (T) k) : Function.Injective (letter hn k a.val) := by
  intro i j e
  rw [letter_eq, letter_eq] at e
  have hi := position_bound hn k a i
  have hj := position_bound hn k a j
  exact (position_strict a.val).injective ((v_primitive hn k).pow_inj (by omega) (by omega) e)

theorem letter_ne_inv (a : Weight (T) k) (i j : Fin n) :
    letter hn k a.val i ≠ (letter hn k a.val j)⁻¹ := by
  intro he
  have hi := position_bound hn k a i
  have hj := position_bound hn k a j
  have hp := position_pos a.val i
  have e : v hn k ^ (position a.val i + position a.val j) = v hn k ^ 0 := by
    rw [pow_add, ← letter_eq, ← letter_eq, he, inv_mul_cancel₀ (letter_ne_zero hn k _ _), pow_zero]
  have := (v_primitive hn k).pow_inj (by omega) (by omega) e
  omega

theorem sum_eps (j l : Fin n) : ∑ i with l ≤ i, eps j i = if l = j then 1 else 0 := by
  have e : (∑ i : Fin n with l ≤ i, if j.val = i.val+1 then (1 : ℤ) else 0) =
      if l < j then 1 else 0 := by
    by_cases h : l < j
    · let p : Fin n := ⟨j.val-1,by omega⟩
      have hp : l ≤ p := by change l.val ≤ j.val - 1; omega
      have he : j.val = p.val+1 := by dsimp [p]; omega
      rw [sum_eq_single_of_mem p (mem_filter.mpr ⟨mem_univ _,hp⟩), ite_eq_left he, ite_eq_left h]
      intro i _ hi
      exact ite_eq_right (by omega)
    rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => ite_eq_right (by have := (mem_filter.mp hi).2; omega)
  simp only [eps,sum_sub_distrib,sum_ite_eq,mem_filter,mem_univ,true_and,e]
  split_ifs <;> omega

theorem position_shift (a b : Fin n → ℕ) (j : Fin n)
    (h : (fun i => (b i : ℤ)) = (fun i => (a i : ℤ)) + eps j) (l : Fin n) :
    position b l = position a l + if l = j then 1 else 0 := by
  apply Int.ofNat_inj.mp
  have e (i) : (b i : ℤ) = a i + eps j i := congrFun h i
  rw [position_eq,position_eq]
  simp only [Nat.cast_add, Nat.cast_sum, e, sum_add_distrib, sum_eps]
  split_ifs <;> omega

theorem letter_shift (a b : Fin n → ℕ) (j : Fin n)
    (h : (fun i => (b i : ℤ)) = (fun i => (a i : ℤ)) + eps j) (l : Fin n) :
    letter hn k b l = letter hn k a l * (if l = j then v hn k else 1) := by
  rw [letter_eq, position_shift a b j h l, pow_add, letter_eq]
  split_ifs <;> simp

theorem letter_shift_neg (a b : Fin n → ℕ) (j : Fin n)
    (h : (fun i => (b i : ℤ)) = (fun i => (a i : ℤ)) + (-eps j)) (l : Fin n) :
    letter hn k b l = letter hn k a l * (if l = j then (v hn k)⁻¹ else 1) := by
  have e : (fun i => (a i : ℤ)) = (fun i => (b i : ℤ)) + eps j := by
    rw [h, neg_add_cancel_right]
  rw [letter_shift hn k b a j e l]
  split_ifs <;> simp [v_ne_zero hn k]

end CatLib.WZW.TypeC
