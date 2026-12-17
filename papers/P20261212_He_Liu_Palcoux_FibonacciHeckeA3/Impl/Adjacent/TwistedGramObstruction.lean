/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.TwistedGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # No simultaneous integral Gram factor

The column bounds are applied to an arbitrary factorization into
nonnegative integral vectors, without a bound on the number of columns.
-/

@[expose] public section
namespace CatLib.MoritaClassification.TwistedGram
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {n : ℕ} (sw : Bool)

private theorem inner_dot (x y : V) : inner x y = x ⬝ᵥ y := by
  simp [inner, dotProduct, Fin.sum_univ_succ, add_assoc]

private theorem form_eq (Q : Mat) (x : V) : form Q x = x ⬝ᵥ (Q *ᵥ x) := by
  simp only [form, inner_dot]
  rfl

private theorem single (f : Fin n → ℤ) (nn : ∀ t, 0 ≤ f t) (t : Fin n) :
    f t ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ t)

private def cost (sw : Bool) (Q : Mat) := ∑ i, ∑ j, Q i j * pivot sw i j

variable (U : Matrix (Fin 7) (Fin n) ℤ) (gram : ∀ i j, U i ⬝ᵥ U j = pivot sw i j)
include gram

private theorem total (Q : Mat) : (∑ t, form Q (Uᵀ t)) = cost sw Q := by
  simp only [form_eq, dotProduct, mulVec, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← gram, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => mul_left_comm ..)

private theorem cut (Q : Mat) (nn : ∀ t, 0 ≤ form Q (Uᵀ t)) (t : Fin n) :
    form Q (Uᵀ t) ≤ cost sw Q :=
  (single _ nn t).trans_eq (total sw U gram Q)

/-- A diagonal entry of the projection onto the row span is at most one.
Here the inverse Gram is scaled by one hundred. -/
private theorem column_bound (t : Fin n) : form (metric sw) (Uᵀ t) ≤ 100 := by
  let x := Uᵀ t
  let y := metric sw *ᵥ x
  let p := Uᵀ *ᵥ y
  have eq : U * Uᵀ = pivot sw := Matrix.ext gram
  have inverse : pivot sw * metric sw = (100 : ℤ) • (1 : Mat) := by
    exact Matrix.ext ((show ∀ b i j, (pivot b * metric b) i j =
      ((100 : ℤ) • (1 : Mat)) i j by decide +kernel) sw)
  have total_p : p ⬝ᵥ p = 100 * (x ⬝ᵥ y) := by
    change (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) = _
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, eq]
    have aux : pivot sw *ᵥ y = (100 : ℤ) • x := by
      dsimp only [y]
      rw [mulVec_mulVec, inverse, smul_mulVec, one_mulVec]
    rw [aux, smul_dotProduct]
    rfl
  have val : p t = x ⬝ᵥ y := rfl
  have sq : p t * p t ≤ p ⬝ᵥ p := single (fun s => p s * p s) (fun _ => mul_self_nonneg _) t
  rw [val, total_p] at sq
  rw [form_eq]
  change x ⬝ᵥ y ≤ 100
  nlinarith


private theorem norm (i : Fin 7) (t : Fin n) : U i t * U i t ≤ pivot sw i i :=
  (single (fun s => U i s * U i s) (fun _ => mul_self_nonneg _) t).trans_eq (gram i i)

private theorem test_column (nn : ∀ i : Fin 7, i < 5 → ∀ t, 0 ≤ U i t) (t : Fin n) :
    test sw (U 0 t) (U 1 t) (U 2 t) (U 3 t) (U 4 t) (U 5 t) (U 6 t) := by
  have range (i : Fin 7) (lt : i < 5) : ∃ a : Fin 3, (a.val : ℤ) = U i t := by
    have small : U i t * U i t ≤ 8 := (norm sw U gram i t).trans
      ((show ∀ s j, pivot s j j ≤ 8 by decide +kernel) sw i)
    have pos := nn i lt t
    have le : U i t ≤ 2 := by nlinarith
    exact ⟨⟨(U i t).toNat,by omega⟩,by simp [Int.toNat_of_nonneg pos]⟩
  obtain ⟨a,ha⟩ := range 0 (by decide)
  obtain ⟨b,hb⟩ := range 1 (by decide)
  obtain ⟨c,hc⟩ := range 2 (by decide)
  obtain ⟨d,hd⟩ := range 3 (by decide)
  obtain ⟨e,he⟩ := range 4 (by decide)
  have f₁ : U 5 t * U 5 t ≤ 3 :=
    (norm sw U gram 5 t).trans ((show ∀ s, pivot s 5 5 ≤ 3 by decide +kernel) sw)
  have g₁ : U 6 t * U 6 t ≤ 8 :=
    (norm sw U gram 6 t).trans ((show ∀ s, pivot s 6 6 ≤ 8 by decide +kernel) sw)
  have f₂ : -1 ≤ U 5 t ∧ U 5 t ≤ 1 := by constructor <;> nlinarith
  have g₂ : -2 ≤ U 6 t ∧ U 6 t ≤ 2 := by constructor <;> nlinarith
  let f : Fin 3 := ⟨(U 5 t + 1).toNat,by omega⟩
  let g : Fin 5 := ⟨(U 6 t + 2).toNat,by omega⟩
  have r := certificate sw a b c d e f g
  rw [ha,hb,hc,hd,he, show (f.val : ℤ) - 1 = U 5 t by dsimp [f]; omega,
    show (g.val : ℤ) - 2 = U 6 t by dsimp [g]; omega] at r
  exact r

private theorem outcome (nn : ∀ i : Fin 7, i < 5 → ∀ t, 0 ≤ U i t)
    (l m : Fin n → ℤ) (ll : ∀ t, 0 ≤ l t) (mm : ∀ t, 0 ≤ m t)
    (yl : l = U 1 + U 2 + U 3 + U 4 - U 0 + U 5)
    (zm : m = U 1 + U 1 + U 2 + U 2 + U 3 + U 3 + U 4 - U 0 + U 6)
    (top : ∀ t, 0 ≤ 4*U 0 t - 10*U 1 t - 7*U 2 t - 11*U 3 t - 3*U 4 t + 6*l t + 3*m t)
    (last : ∀ t, ∃ r : ℤ, 0 ≤ r ∧ 6*U 0 t - 6*U 1 t - 6*U 2 t - 4*U 4 t +
      8*l t + 2*m t + (if sw then m t - U 4 t - 2*l t else 0) = 2*r)
    (t : Fin n) :
    if sw then
      0 ≤ form q10 (Uᵀ t) ∧ (form q10 (Uᵀ t) ≤ 6 →
      0 ≤ form q11 (Uᵀ t) ∧ (form q11 (Uᵀ t) ≤ 40 →
      0 ≤ form q12 (Uᵀ t) ∧ (form q12 (Uᵀ t) ≤ 6 → U 0 t * U 3 t = 0)))
    else 0 ≤ form q00 (Uᵀ t) ∧ (form q00 (Uᵀ t) ≤ 19 → 0 ≤ form q01 (Uᵀ t)) := by
  have h := test_column sw U gram nn t
  have small : U 1 t * U 4 t ≤ 1 :=
    (single (fun s => U 1 s * U 4 s)
      (fun s => mul_nonneg (nn 1 (by decide) s) (nn 4 (by decide) s)) t).trans_eq
      ((gram 1 4).trans ((show ∀ b, pivot b 1 4 = 1 by decide +kernel) sw))
  have bound (eq : sw = true) : U 4 t ≤ 1 := by
    have r := norm sw U gram 4 t
    rw [eq, show pivot true 4 4 = 3 by decide +kernel] at r
    nlinarith
  have vec : ![U 0 t,U 1 t,U 2 t,U 3 t,U 4 t,U 5 t,U 6 t] = Uᵀ t := by
    ext i
    fin_cases i <;> rfl
  have hz : 2*U 1 t + 2*U 2 t + 2*U 3 t + U 4 t - U 0 t + U 6 t = m t := by
    simp only [zm, Pi.add_apply, Pi.sub_apply]
    omega
  unfold test at h
  dsimp only at h
  have hy : U 1 t + U 2 t + U 3 t + U 4 t - U 0 t + U 5 t = l t := (congrFun yl t).symm
  rw [vec, hy, hz] at h
  obtain ⟨r,nr,eq⟩ := last t
  exact h small bound (top t) (ll t) (mm t) (by omega) (by omega) (column_bound sw U gram t)

omit gram

private def Z (sw : Bool) : Matrix (Fin 9) (Fin 9) ℤ := !![
   1, 0, 0, 0, 0, 0, 0, 0, 0;
   0, 1, 0, 0, 0, 0, 0, 0, 0;
   0, 0, 1, 0, 0, 0, 0, 0, 0;
   0, 0, 0, 1, 0, 0, 0, 0, 0;
   0, 0, 0, 0, 1, 0, 0, 0, 0;
   1,-1,-1,-1,-1, 1, 0, 0, 0;
   1,-2,-2,-2,-1, 0, 1, 0, 0;
   4,-10,-7,-11,-3,6,3,-1,0;
   6,-6,-6,0,(if sw then -5 else -4),(if sw then 6 else 8),(if sw then 3 else 2),0,-2]

private def emb (i : Fin 7) : Fin 9 := ⟨i.val, by omega⟩

private theorem pivot_check : ∀ (b : Bool) (i j : Fin 7),
    (Z b * block b * (Z b)ᵀ) (emb i) (emb j) = pivot b i j := by decide +kernel

private theorem rel_check : ∀ (b : Bool),
    (Z b * block b * (Z b)ᵀ) 7 7 = 0 ∧ (Z b * block b * (Z b)ᵀ) 8 8 = 0 := by decide +kernel

/-- The nine selected rows alone rule out every integral factor. -/
theorem impossible (P : Matrix (Fin 9) (Fin n) ℤ) (nn : ∀ i t, 0 ≤ P i t)
    (g : ∀ i j, P i ⬝ᵥ P j = block sw i j) : False := by
  let W := Z sw * P
  let A : Matrix (Fin 7) (Fin n) ℤ := Matrix.of (fun i => W (emb i))
  have hW : W * Wᵀ = Z sw * block sw * (Z sw)ᵀ := by
    have eq : P * Pᵀ = block sw := Matrix.ext g
    dsimp only [W]
    rw [Matrix.transpose_mul, ← eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have z7 : W 7 = 0 := dotProduct_self_eq_zero.mp
    ((congrArg (fun R : Matrix (Fin 9) (Fin 9) ℤ => R 7 7) hW).trans (rel_check sw).1)
  have z8 : W 8 = 0 := dotProduct_self_eq_zero.mp
    ((congrArg (fun R : Matrix (Fin 9) (Fin 9) ℤ => R 8 8) hW).trans (rel_check sw).2)
  have gramA (i j : Fin 7) : A i ⬝ᵥ A j = pivot sw i j :=
    (congrArg (fun R : Matrix (Fin 9) (Fin 9) ℤ => R (emb i) (emb j)) hW).trans (pivot_check sw i j)
  have first (i : Fin 7) (lt : i < 5) (t : Fin n) : 0 ≤ A i t := by
    have r : A i t = P (emb i) t := by
      have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases small with rfl|rfl|rfl|rfl|rfl <;>
        simp [A,W,Z,emb,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    rw [r]
    exact nn _ _
  have yy : P 5 = A 1 + A 2 + A 3 + A 4 - A 0 + A 5 := by
    ext t
    simp [A,W,Z,emb,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    omega
  have zz : P 6 = A 1 + A 1 + A 2 + A 2 + A 3 + A 3 + A 4 - A 0 + A 6 := by
    ext t
    simp [A,W,Z,emb,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    omega
  have a := outcome sw A gramA first (P 5) (P 6) (nn 5) (nn 6) yy zz
  have b := a (fun t => by
    have r := congrFun z7 t
    have s := nn 7 t
    simp [A,W,Z,emb,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] at r ⊢
    omega) (fun t => by
    refine ⟨P 8 t, nn 8 t, ?_⟩
    have r := congrFun z8 t
    cases sw <;> simp [A,W,Z,emb,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] at r ⊢ <;> omega)
  clear a
  cases sw with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at b
    have c := cut false A gramA q00 (fun i => (b i).1)
    rw [show cost false q00 = 19 by decide +kernel] at c
    have d := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (b i).2 (c i))
    rw [total false A gramA, show cost false q01 = -1 by decide +kernel] at d
    omega
  | true =>
    simp only [↓reduceIte] at b
    have c := cut true A gramA q10 (fun i => (b i).1)
    rw [show cost true q10 = 6 by decide +kernel] at c
    have d := cut true A gramA q11 (fun i => ((b i).2 (c i)).1)
    rw [show cost true q11 = 40 by decide +kernel] at d
    have e := cut true A gramA q12 (fun i => (((b i).2 (c i)).2 (d i)).1)
    rw [show cost true q12 = 6 by decide +kernel] at e
    have z (i) := (((b i).2 (c i)).2 (d i)).2 (e i)
    have r := gramA 0 3
    simp only [dotProduct, z, Finset.sum_const_zero, show pivot true 0 3 = 1 by decide +kernel] at r
    omega

end CatLib.MoritaClassification.TwistedGram
