/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:07:08 +08:00
-/
module

public import CatLib.Modular.WZW.TypeALetter
public import CatLib.Modular.WZW.CartanFactor

/-! # Eigenvalues of the vector representation in type A

The Gram matrix of its weights is the orthogonal projection off the
all-ones vector. A shift by a single vector letter therefore multiplies
every eigenvalue by a common phase and the selected one by an extra
primitive root of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
local notation "T" => A n hn
local notation "L" => Fin n → ℤ
local notation "κ" => shiftedLevel (T) k
local notation "Z" => 2 * (Real.pi : ℂ) * Complex.I

/-- Pairing of two integral weights written in Dynkin coordinates. -/
def pair (x : L) : (L) →+ ℝ where
  toFun y := (T).levelForm.form ((T).dynkinCoordinates.symm x) ((T).dynkinCoordinates.symm y)
  map_zero' := by
    have he := (T).lattice_add 0 0
    rw [add_zero, left_eq_add] at he
    rw [he, Submodule.coe_zero, map_zero]
  map_add' a b := by rw [lattice_add, Submodule.coe_add, map_add]

theorem pair_add (x y z : L) : pair hn (x+y) z = pair hn x z + pair hn y z := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [(T).lattice_add, Submodule.coe_add, LinearMap.map_add₂]

theorem pair_cartan (x : L) (i : Fin n) : pair hn x ((T).cartan i) = x i := by
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [lattice_simple, map_smul, smul_eq_mul, ← dynkinCoordinates_apply, Equiv.apply_symm_apply]
  simp [corootScale, d, lacing]

/-- The vector weights form a regular simplex. -/
theorem pair_eps (j l : Fin (n+1)) :
    pair hn (eps j) (eps l) = -1 / ((n : ℝ) + 1) + if l = j then 1 else 0 := by
  let d := pair hn (eps j) (eps 0) - if 0 = j then 1 else 0
  have h (m : Fin (n+1)) : pair hn (eps j) (eps m) = d + if m = j then 1 else 0 := by
    induction m using Fin.induction with
    | zero => exact (sub_add_cancel _ _).symm
    | succ i ih =>
      have e := congrArg (pair hn (eps j)) (eps_step hn i)
      rw [map_add, pair_cartan, ih] at e
      simp only [eps, Int.cast_sub, apply_ite Int.cast, Int.cast_one, Int.cast_zero] at e
      simp only [eq_comm (a := j) (b := i.castSucc), eq_comm (a := j) (b := i.succ)] at e
      linear_combination e
  have he : (n+1 : ℝ) * d + 1 = 0 := by
    have e := congrArg (pair hn (eps j)) (sum_eps (n := n))
    rw [map_sum, map_zero] at e
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    exact e
  have hd : d = -1 / ((n : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [h,hd]

private theorem letter_exp (a : Fin n → ℕ) (j : Fin (n+1)) :
    letter hn k a j =
      Complex.exp ((pair hn (fun i => (a i : ℤ)+1) (eps j) / κ : ℝ) * (Z)) := rfl

theorem letter_shift (a b : Fin n → ℕ) (j : Fin (n+1))
    (h : (fun i => (b i : ℤ)) = (fun i => (a i : ℤ)) + eps j) (l : Fin (n+1)) :
    letter hn k b l = u hn k * letter hn k a l * (if l = j then v hn k else 1) := by
  have e : (fun i => (b i : ℤ)+1) = (fun i => (a i : ℤ)+1) + eps j := by
    ext i
    have g := congrFun h i
    simp only [Pi.add_apply] at g ⊢
    rw [g, add_right_comm]
  rw [letter_exp, e, pair_add, pair_eps, letter_exp, u, v, ← div_div]
  split_ifs <;> simp only [← Complex.exp_add, mul_one] <;> congr 1 <;> push_cast <;> ring

theorem letter_step (a : Fin n → ℕ) (i : Fin n) :
    letter hn k a i.castSucc = v hn k ^ (a i+1) * letter hn k a i.succ := by
  rw [letter_exp, ← eps_step hn i, map_add, pair_cartan, letter_exp,
    v, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Strict prefix sums of the shifted label measure the positions
of the letters around the circle. -/
def prefixSum (a : Fin n → ℕ) (j : Fin (n+1)) : ℕ :=
  ∑ i : Fin n with i.castSucc < j, (a i+1)

theorem prefix_succ (a : Fin n → ℕ) (i : Fin n) :
    prefixSum a i.succ = prefixSum a i.castSucc + (a i+1) := by
  have e : (Finset.univ.filter fun l : Fin n => l.castSucc < i.succ) =
      insert i (Finset.univ.filter fun l : Fin n => l.castSucc < i.castSucc) := by
    ext l
    simp [le_iff_eq_or_lt]
  rw [prefixSum, prefixSum, e, Finset.sum_insert (by simp), add_comm]

theorem prefix_strict (a : Fin n → ℕ) : StrictMono (prefixSum a) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [prefix_succ]
  omega

theorem prefix_bound (a : Weight (T) k) (j : Fin (n+1)) : prefixSum a.val j < κ := by
  have h : (∑ i : Fin n, a.val i) ≤ k := by
    simpa [level,comark] using a.property
  unfold prefixSum
  apply lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, shiftedLevel, dualCoxeter_A]
  exact lt_of_le_of_lt (Nat.add_le_add_right h n) (by omega)

theorem letter_prefix (a : Fin n → ℕ) (j : Fin (n+1)) :
    v hn k ^ prefixSum a j * letter hn k a j = letter hn k a 0 := by
  induction j using Fin.induction with
  | zero => simp [prefixSum]
  | succ i ih =>
    rw [prefix_succ, pow_add, mul_assoc, ← letter_step, ih]

/-- At every interior label, the vector eigenvalues are pairwise distinct. -/
theorem letter_injective (a : Weight (T) k) : Function.Injective (letter hn k a.val) := by
  intro i j e
  have h := (letter_prefix hn k a.val i).trans (letter_prefix hn k a.val j).symm
  rw [e] at h
  have hp : IsPrimitiveRoot (v hn k) κ := Complex.isPrimitiveRoot_exp κ (shiftedLevel_pos _ _).ne'
  exact (prefix_strict a.val).injective (hp.pow_inj (prefix_bound hn k a i) (prefix_bound hn k a j)
    (mul_right_cancel₀ (letter_ne_zero hn k _ _) h))

end CatLib.WZW.TypeA
