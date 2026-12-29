/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:53:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.ClebschIntertwining
public import CatLib.HopfAlgebra.Quantum.SL2.WeylTensor

/-! # The fundamental tensor rule up to the first affine wall

Both inclusions and both projections commute with the entire family of
divided powers and preserve the integer grading. The proof divides by
quantum factorials only within the given strings.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open Matrix QuantumSL2Generator QuantumGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] (q : kˣ)
local notation "Q" => quantumInteger k q

theorem normalized (n : ℕ) : (moduleData q n).IsNormalized q := fun _ _ => rfl

theorem nil_of_factorial {n : ℕ} (h : ∀ j : ℕ, 0 < j → j ≤ n → Q j ≠ 0)
    (d : RootOperator) (r : ℕ) (e : quantumFactorial q r = 0) :
    (moduleData q n).ops d.gen ^ r = 0 := by
  have hr : n < r := by
    by_contra! hr
    exact factorial_ne_zero q (fun j a b => h j a (b.trans hr)) e
  cases d
  · exact E_pow_zero q n hr
  · exact F_pow_zero q n hr

theorem tensor_normalized {a b : ℕ}
    (h : ∀ j : ℕ, 0 < j → j ≤ a+b → Q j ≠ 0) :
    (DividedOperators.tensor q (moduleData q a) (moduleData q b)).IsNormalized q := by
  intro d r
  by_cases e : quantumFactorial q r = 0
  · have hr : a+b < r := by
      by_contra! hr
      exact factorial_ne_zero q (fun j x y => h j x (y.trans hr)) e
    rw [DividedOperators.tensor_vanish q _ _ _ (fun _ => divided_zero q a d)
      (fun _ => divided_zero q b d) hr, normalizedPower,e, _root_.inv_zero,zero_smul]
  · rw [normalizedPower, DividedOperators.tensor_pow q _ _ d (normalized q a) (normalized q b)
      (conjugate_F q a) (conjugate_E q b)
      (nil_of_factorial q (fun j x y => h j x (by omega)) d)
      (nil_of_factorial q (fun j x y => h j x (by omega)) d),inv_smul_smul₀ e]

variable (n : ℕ) (hq : (q : k) ≠ (q : k)⁻¹)
    (h : ∀ j : ℕ, 0 < j → j ≤ n+2 → quantumInteger k q j ≠ 0)
local notation "P" => DividedOperators.tensor q (moduleData q (n+1)) (std q)

include hq h

theorem pair_normalized : (P).IsNormalized q := by
  rw [← moduleData_one q hq]
  exact tensor_normalized q h

theorem up_divided : DividedIntertwines (P) (moduleData q (n+2)) (up q n) where
  basic := up_basic q n hq
  powers d r := by
    rw [pair_normalized q n hq h d r, normalized q (n+2) d r]
    exact normalizedPower_intertwines q (up_basic q n hq _) r
  weights := up_weights q n

theorem down_divided : DividedIntertwines (P) (moduleData q n) (down q n) where
  basic := down_basic q n hq
  powers d r := by
    rw [pair_normalized q n hq h d r, normalized q n d r]
    exact normalizedPower_intertwines q (down_basic q n hq _) r
  weights := down_weights q n

omit hq h in
private theorem projection_comm {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
    [DecidableEq I] [DecidableEq J] {i : Matrix I J k} {j : Matrix I M k}
    {p : Matrix J I k} {r : Matrix M I k}
    (s : i * p + j * r = 1) (a : p * i = 1) (b : p * j = 0)
    {x : Matrix I I k} {y : Matrix J J k} {z : Matrix M M k}
    (u : x * i = i * y) (v : x * j = j * z) :
    y * p = p * x := by
  conv_rhs => rw [← Matrix.mul_one (p * x), ← s]
  rw [Matrix.mul_add, ← Matrix.mul_assoc (p*x), Matrix.mul_assoc p x i, u,
    ← Matrix.mul_assoc p i y, a,Matrix.one_mul, ← Matrix.mul_assoc (p*x),
    Matrix.mul_assoc p x j, v, ← Matrix.mul_assoc p j z,b, Matrix.zero_mul,
    Matrix.zero_mul,add_zero]

omit hq in
theorem denominator : Q (n+2) ≠ 0 := by
  simpa using h (n+2) (by omega) le_rfl

theorem upProj_divided : DividedIntertwines (moduleData q (n+2)) (P) (upProj q n) where
  basic g := by
    have z := denominator q n h
    obtain ⟨a,b,_⟩ := orthogonality q n z
    exact projection_comm (total q n z) a b (up_basic q n hq g) (down_basic q n hq g)
  powers d r := by
    have z := denominator q n h
    obtain ⟨a,b,_⟩ := orthogonality q n z
    exact projection_comm (total q n z) a b (up_divided q n hq h |>.powers d r)
      (down_divided q n hq h |>.powers d r)
  weights j i e := by
    have eq : deg i = j.val := by by_contra hn; simp [upProj, hn] at e
    unfold deg at eq
    simp only [moduleData,DividedOperators.tensor,std,wt]
    split <;> omega

theorem downProj_divided : DividedIntertwines (moduleData q n) (P) (downProj q n) where
  basic g := by
    have z := denominator q n h
    obtain ⟨_,_,b,a⟩ := orthogonality q n z
    exact projection_comm ((add_comm _ _).trans (total q n z)) a b
      (down_basic q n hq g) (up_basic q n hq g)
  powers d r := by
    have z := denominator q n h
    obtain ⟨_,_,b,a⟩ := orthogonality q n z
    exact projection_comm ((add_comm _ _).trans (total q n z)) a b
      (down_divided q n hq h |>.powers d r) (up_divided q n hq h |>.powers d r)
  weights j i e := by
    have eq : deg i = j.val+1 := by by_contra hn; simp [downProj, hn] at e
    unfold deg at eq
    simp only [moduleData,DividedOperators.tensor,std,wt]
    split <;> omega

end CatLib.QuantumSL2.Weyl
