/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:22:57 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Harmonics
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Rational enclosures for two small regular polygons -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Real
variable {x l u : ℝ}

private def c (x : ℝ) := 2 * cos x

private theorem seed {a b : ℝ} (ha : 0 ≤ a) (lo : a ≤ x) (hi : x ≤ b) (hb : b ≤ 1)
    (L : l ≤ 2-b^2-5*b^4/48) (U : 2-a^2+5*b^4/48 ≤ u) :
    l ≤ c x ∧ c x ≤ u := by
  have z := ha.trans lo
  have e := cos_bound (show |x| ≤ 1 by rw [abs_of_nonneg z]; exact hi.trans hb)
  rw [abs_of_nonneg z] at e
  have q := abs_le.mp e
  have h := pow_le_pow_left₀ z hi 4
  unfold c
  constructor <;> linarith [pow_le_pow_left₀ z hi 2,pow_le_pow_left₀ ha lo 2]

private theorem dbl {a b : ℝ} (h : a ≤ c x ∧ c x ≤ b) (pos : 0 ≤ a)
    (L : l ≤ a^2-2) (U : b^2-2 ≤ u) : l ≤ c (2*x) ∧ c (2*x) ≤ u := by
  rw [show c (2*x) = (c x)^2-2 by unfold c; rw [cos_two_mul]; ring]
  constructor <;> linarith [pow_le_pow_left₀ pos h.1 2,pow_le_pow_left₀ (pos.trans h.1) h.2 2]

private theorem triple {a b : ℝ} (h : a ≤ c x ∧ c x ≤ b) (pos : 0 ≤ a)
    (L : l ≤ a^3-3*b) (U : b^3-3*a ≤ u) : l ≤ c (3*x) ∧ c (3*x) ≤ u := by
  rw [show c (3*x) = (c x)^3-3*c x by unfold c; rw [cos_three_mul]; ring]
  constructor <;> linarith [pow_le_pow_left₀ pos h.1 3,pow_le_pow_left₀ (pos.trans h.1) h.2 3]

def vertex (p : ℕ) := Complex.exp (2 * π * Complex.I / p)
theorem vertex_prim {p : ℕ} (hp : p ≠ 0) : IsPrimitiveRoot (vertex p) p :=
  Complex.isPrimitiveRoot_exp _ hp

private theorem coord (p i : ℕ) : tone (vertex p) 1 i = c (i*(2*π/p)) := by
  unfold vertex tone c
  rw [mul_one,← Complex.exp_nat_mul,show (i:ℂ) * (2*π*Complex.I / p) =
    ((i*(2*π/p):ℝ):ℂ) * Complex.I by push_cast; ring,Complex.exp_ofReal_mul_I_re]

private theorem back {y : ℝ} (e : y = π-x) : c y = -c x := by
  rw [e,c,c,cos_pi_sub,mul_neg]

def cent (p i : ℕ) : ℤ :=
  if p = 11 then
    if i = 1 then 168 else if i = 2 then 83 else if i = 3 then -28 else
      if i = 4 then -131 else if i = 5 then -192 else 200
  else
    if i = 1 then 177 else if i = 2 then 114 else if i = 3 then 24 else
      if i = 4 then -71 else if i = 5 then -150 else if i = 6 then -194 else 200

private theorem estimate11 {i : ℕ} (hi : 0 < i) (top : i ≤ 5) :
    |100 * tone (vertex 11) 1 i - (cent 11 i : ℝ)| ≤ 2 := by
  let x := π/22
  have e0 : 1979564/1000000 ≤ c (x) ∧ c (x) ≤ 1979652/1000000 :=
    seed (a := 1427996/10000000) (b := 1427997/10000000) (by norm_num)
      (by unfold x; linarith [pi_gt_d6]) (by unfold x; linarith [pi_lt_d6])
      (by norm_num) (by norm_num) (by norm_num)
  have e1 : 1918673/1000000 ≤ c (2*x) ∧ c (2*x) ≤ 1919023/1000000 :=
    dbl e0 (by norm_num) (by norm_num) (by norm_num)
  have e2 : 1681306/1000000 ≤ c (2*(2*x)) ∧ c (2*(2*x)) ≤ 1682650/1000000 :=
    dbl e1 (by norm_num) (by norm_num) (by norm_num)
  have e3 : 826789/1000000 ≤ c (2*(2*(2*x))) ∧ c (2*(2*(2*x))) ≤ 831312/1000000 :=
    dbl e2 (by norm_num) (by norm_num) (by norm_num)
  have e4 : -1316420/1000000 ≤ c (2*(2*(2*(2*x)))) ∧ c (2*(2*(2*(2*x)))) ≤ -1308920/1000000 :=
    dbl e3 (by norm_num) (by norm_num) (by norm_num)
  have e5 : -296000/1000000 ≤ c (3*(2*(2*x))) ∧ c (3*(2*(2*x))) ≤ -279000/1000000 :=
    triple e2 (by norm_num) (by norm_num) (by norm_num)
  rw [coord,abs_le]
  interval_cases i
  · norm_num [cent]
    rw [show 2*π/11 = 2*(2*x) by unfold x; ring]
    constructor <;> linarith only [e2]
  · norm_num [cent]
    rw [show 2*(2*π/11) = 2*(2*(2*x)) by unfold x; ring]
    constructor <;> linarith only [e3]
  · norm_num [cent]
    rw [show 3*(2*π/11) = 3*(2*(2*x)) by unfold x; ring]
    constructor <;> linarith only [e5]
  · norm_num [cent]
    rw [show 4*(2*π/11) = 2*(2*(2*(2*x))) by unfold x; ring]
    constructor <;> linarith only [e4]
  · norm_num [cent]
    rw [back (x := 2*x) (by unfold x; ring)]
    constructor <;> linarith only [e1]

private theorem estimate13 {i : ℕ} (hi : 0 < i) (top : i ≤ 6) :
    |100 * tone (vertex 13) 1 i - (cent 13 i : ℝ)| ≤ 2 := by
  let x := π/26
  have e0 : 1985377/1000000 ≤ c (x) ∧ c (x) ≤ 1985423/1000000 :=
    seed (a := 1208304/10000000) (b := 1208305/10000000) (by norm_num)
      (by unfold x; linarith [pi_gt_d6]) (by unfold x; linarith [pi_lt_d6])
      (by norm_num) (by norm_num) (by norm_num)
  have e1 : 1941721/1000000 ≤ c (2*x) ∧ c (2*x) ≤ 1941905/1000000 :=
    dbl e0 (by norm_num) (by norm_num) (by norm_num)
  have e2 : 1770280/1000000 ≤ c (2*(2*x)) ∧ c (2*(2*x)) ≤ 1770996/1000000 :=
    dbl e1 (by norm_num) (by norm_num) (by norm_num)
  have e3 : 1133891/1000000 ≤ c (2*(2*(2*x))) ∧ c (2*(2*(2*x))) ≤ 1136427/1000000 :=
    dbl e2 (by norm_num) (by norm_num) (by norm_num)
  have e4 : -714292/1000000 ≤ c (2*(2*(2*(2*x)))) ∧ c (2*(2*(2*(2*x)))) ≤ -708533/1000000 :=
    dbl e3 (by norm_num) (by norm_num) (by norm_num)
  have e5 : 234000/1000000 ≤ c (3*(2*(2*x))) ∧ c (3*(2*(2*x))) ≤ 244000/1000000 :=
    triple e2 (by norm_num) (by norm_num) (by norm_num)
  have e6 : 1495000/1000000 ≤ c (3*(2*x)) ∧ c (3*(2*x)) ≤ 1498000/1000000 :=
    triple e1 (by norm_num) (by norm_num) (by norm_num)
  rw [coord,abs_le]
  interval_cases i
  · norm_num [cent]
    rw [show 2*π/13 = 2*(2*x) by unfold x; ring]
    constructor <;> linarith only [e2]
  · norm_num [cent]
    rw [show 2*(2*π/13) = 2*(2*(2*x)) by unfold x; ring]
    constructor <;> linarith only [e3]
  · norm_num [cent]
    rw [show 3*(2*π/13) = 3*(2*(2*x)) by unfold x; ring]
    constructor <;> linarith only [e5]
  · norm_num [cent]
    rw [show 4*(2*π/13) = 2*(2*(2*(2*x))) by unfold x; ring]
    constructor <;> linarith only [e4]
  · norm_num [cent]
    rw [back (x := 3*(2*x)) (by unfold x; ring)]
    constructor <;> linarith only [e6]
  · norm_num [cent]
    rw [back (x := 2*x) (by unfold x; ring)]
    constructor <;> linarith only [e1]


variable {p : ℕ} {u : ℂ}

def foldIndex (p k : ℕ) := min (k%p) (p-k%p)

theorem fold_le (p k : ℕ) : foldIndex p k ≤ p/2 := by unfold foldIndex; omega

theorem fold_eq (p k : ℕ) (hp : p ≠ 0) (l : ℕ) :
    tone (vertex p) 1 (k*l) = tone (vertex p) 1 (foldIndex p k * l) := by
  have h := vertex_prim hp
  have base : vertex p ^ k = vertex p ^ (k%p) := by
    conv => lhs; rw [← Nat.mod_add_div k p, pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
  unfold tone foldIndex
  rw [pow_mul,pow_mul,base]
  rcases le_total (k%p) (p-k%p) with e|e
  · rw [min_eq_left e]
  rw [min_eq_right e]
  have norm : ‖vertex p ^ (k%p)‖ = 1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one hp,one_pow]
  have q : vertex p ^ (p-k%p) = starRingEnd ℂ (vertex p ^ (k%p)) := by
    rw [← Complex.inv_eq_conj norm]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel (Nat.mod_lt k (by omega : 0 < p)).le,h.pow_eq_one]
  rw [q,← map_pow,mul_one,mul_one,Complex.conj_re]

def approxTone (p k : ℕ) : ℤ := cent p (foldIndex p k)

theorem estimate (hp : p = 11 ∨ p = 13) (k : ℕ) :
    |100 * tone (vertex p) 1 k - (approxTone p k : ℝ)| ≤ 2 := by
  have eq := fold_eq p k (by omega) 1
  simp only [mul_one] at eq
  rw [eq,approxTone]
  have le := fold_le p k
  by_cases z : foldIndex p k = 0
  · simp [z,tone,cent]
    norm_num
  rcases hp with rfl|rfl
  · exact estimate11 (by omega) le
  · exact estimate13 (by omega) le

theorem frequency (hp : 1 < p) (h : IsPrimitiveRoot u p) :
    ∃ i, 0 < i ∧ i ≤ p/2 ∧ ∀ k, tone u 1 k = tone (vertex p) 1 (i*k) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨i,hi,e⟩ := (vertex_prim (by omega : p ≠ 0)).eq_pow_of_pow_eq_one h.pow_eq_one
  have ne : i ≠ 0 := by
    rintro rfl
    exact h.ne_one hp (by simpa using e.symm)
  refine ⟨foldIndex p i,by unfold foldIndex; rw [Nat.mod_eq_of_lt hi]; omega,fold_le _ _,?_⟩
  intro k
  rw [← fold_eq p i (by omega),← e,tone,tone,pow_mul]

end CatLib.CyclotomicMean.Harmonic
