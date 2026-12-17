/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:47:02 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBPosition

/-! # Vector eigenvalues in the odd orthogonal alcove

Every pair of distinct letters has a nontrivial quotient and a
nontrivial product. This separates signed pairs even at the first
position where a letter may coincide with its own inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Fin n → ℤ
local notation "U" => spinNode hn

def pair (x : L) : (L) →+ ℝ where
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

theorem pair_eps (x : L) (j : Fin n) :
    2 * pair hn x (eps j) = (doubled j x : ℝ) := by
  suffices ∀ m : ℕ, ∀ j : Fin n, n ≤ j.val + m →
      2 * pair hn x (eps j) = (doubled j x : ℝ) from this n j (by omega)
  intro m
  induction m with
  | zero => intro j h; omega
  | succ m ih =>
    intro j h
    have hu := spinNode_last hn
    by_cases he : j = (U)
    · rw [he,doubled_last hn,eps_last hn (U) hu,pair_cartan]
      simp [corootScale,d,lacing,hu]
    let l : Fin n := ⟨j.val+1,by omega⟩
    have hl : j.val+1 = l.val := rfl
    rw [← eps_step hn j l hl, map_add, pair_cartan, mul_add, ih l (by omega)]
    have e := congrArg Int.cast (α := ℤ) (β := ℝ) (doubled_step x j l hl)
    simp [corootScale,d,lacing,show j.val+1 ≠ n by omega]
    push_cast at e
    linarith

variable (k : ℕ)
local notation "κ" => shiftedLevel (T) k

def halfStep : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ↑(2 * (κ)))

theorem halfStep_primitive : IsPrimitiveRoot (halfStep hn k) (2*(κ)) :=
  Complex.isPrimitiveRoot_exp _ (by have := (T).shiftedLevel_pos k; omega)

theorem halfStep_sq : halfStep hn k ^ 2 = v hn k := by
  rw [halfStep,v,← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← div_div]
  ring

theorem halfStep_ne_zero : halfStep hn k ≠ 0 := Complex.exp_ne_zero _

theorem letter_eq (a : Fin n → ℕ) (j : Fin n) :
    letter hn k a j = halfStep hn k ^ position hn a j := by
  let x : L := fun i => (a i : ℤ) + 1
  have he := congrArg Complex.ofReal (pair_eps hn x j)
  change Complex.exp ((pair hn x (eps j) / κ : ℝ) * (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [halfStep, ← Complex.exp_int_mul]
  congr 1
  push_cast at he ⊢
  change _ = ((position hn a j : ℤ) : ℂ) at he
  rw [← he, ← div_div]
  ring

def halfLetter (a : Fin n → ℕ) (j : Fin n) : ℂ :=
  Complex.exp ((position hn a j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / ↑(4 * (κ)))

theorem halfLetter_sq (a : Fin n → ℕ) (j : Fin n) :
    halfLetter hn k a j ^ 2 = letter hn k a j := by
  rw [halfLetter, ← Complex.exp_nat_mul, letter_eq, halfStep, ← Complex.exp_int_mul]
  congr 1
  push_cast
  simp only [← div_div]
  ring

theorem letter_shift (a b : Fin n → ℕ) (j : Fin n)
    (h : (fun i => (b i : ℤ)) = (fun i => (a i : ℤ)) + eps j) (l : Fin n) :
    letter hn k b l = letter hn k a l * (if l = j then v hn k else 1) := by
  rw [letter_eq,position_shift hn a b (true,j) h,letter_eq,zpow_add₀ (halfStep_ne_zero hn k)]
  by_cases e : l = j <;> simp [e,halfStep_sq]

theorem letter_shift_neg (a b : Fin n → ℕ) (j : Fin n)
    (h : (fun i => (b i : ℤ)) = (fun i => (a i : ℤ)) + (-eps j)) (l : Fin n) :
    letter hn k b l = letter hn k a l * (if l = j then (v hn k)⁻¹ else 1) := by
  have e : (fun i => (a i : ℤ)) = (fun i => (b i : ℤ)) + eps j := by
    rw [h, neg_add_cancel_right]
  rw [letter_shift hn k b a j e l]
  split_ifs <;> simp [v_ne_zero hn k]

theorem y_eq_iff (a b : Fin n → ℕ) (i j : Fin n) :
    y hn k a i = y hn k b j ↔ letter hn k a i = letter hn k b j ∨
      letter hn k a i * letter hn k b j = 1 := by
  have hi := letter_ne_zero hn k a i
  have hj := letter_ne_zero hn k b j
  unfold y
  rw [← sub_eq_zero (a := letter hn k a i) (b := letter hn k b j),
    ← sub_eq_zero (a := _ * _), ← mul_eq_zero]
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem y_injective (a : Weight (T) k) : Function.Injective (y hn k a.val) := by
  suffices ∀ i j, i < j → y hn k a.val i ≠ y hn k a.val j by
    intro i j e
    exact le_antisymm (le_of_not_gt (fun g => this _ _ g e.symm))
      (le_of_not_gt (fun g => this _ _ g e))
  intro i j hij he
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := position_pair_bounds hn a i j hij
  rw [y_eq_iff,letter_eq,letter_eq,← div_eq_one_iff_eq (zpow_ne_zero _ (halfStep_ne_zero hn k)),
    ← zpow_sub₀ (halfStep_ne_zero hn k), ← zpow_add₀ (halfStep_ne_zero hn k),
    (halfStep_primitive hn k).zpow_eq_one_iff_dvd, (halfStep_primitive hn k).zpow_eq_one_iff_dvd] at he
  rcases he with he|he <;> have := Int.le_of_dvd (by omega) he <;> omega

end CatLib.WZW.TypeB
