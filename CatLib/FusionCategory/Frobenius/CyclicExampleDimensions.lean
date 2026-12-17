/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:23:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExampleRules

/-! # Spectral FP dimensions and sums over sets of simples of the cyclic example -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ}

def degree (v : Word n) : ℕ := ∏ i, RepS3.degree (v i)

def dim (x : Label n) := degree x.2

theorem degree_pos (v : Word n) : 0 < degree v :=
  Finset.prod_pos fun i _ => (show ∀ j, 0 < RepS3.degree j by decide) (v i)

theorem product_degree (u v : Word n) :
    degree u * degree v = ∑ w, product u v w * degree w := by
  simp only [degree,product,← Finset.prod_mul_distrib,local_degree]
  exact Fintype.prod_sum (κ := fun _ : Fin n => Color)
    (fun i c => localCoeff (u i) (v i) c * RepS3.degree c)

variable [NeZero n]

theorem degree_shift (v : Word n) (g : Fin n) : degree (shift g v) = degree v :=
  Equiv.prod_comp (Equiv.subRight g) (fun i => RepS3.degree (v i))

theorem dim_mul (x y : Label n) : dim x * dim y = ∑ z, coeff x y z * dim z := by
  rw [sum_coeff]
  exact (congrArg (degree x.2 * ·) (degree_shift y.2 x.1).symm).trans (product_degree _ _)

theorem character {r : ℕ} (e : Fin r ≃ Label n) :
    (table e).DimensionCharacter (fun i => (dim (e i) : ℝ)) := by
  constructor
  · intro i
    exact_mod_cast degree_pos (e i).2
  · intro i j
    have h := dim_mul (e i) (e j)
    rw [← Equiv.sum_comp e] at h
    unfold table
    exact_mod_cast h

/-- The integer sizes used in the example are the spectral FP dimensions. -/
theorem spectral {r : ℕ} (e : Fin r ≃ Label n) (i : Fin r) :
    (table e).fpDim i = (dim (e i) : ℝ) := (character e).fpDim_eq _

/-- Total dimension of a set of simple labels. -/
def mass (s : Set (Label n)) : ℕ := ∑ x, if x ∈ s then dim x ^ 2 else 0

theorem mass_spectral {r : ℕ} (e : Fin r ≃ Label n) (s : Set (Label n)) :
    (mass s : ℝ) = ∑ i, if e i ∈ s then (table e).fpDim i ^ 2 else 0 := by
  rw [mass,← Equiv.sum_comp e]
  simp only [spectral,Nat.cast_sum,Nat.cast_ite,Nat.cast_pow,Nat.cast_zero]

omit [NeZero n] in
theorem global_mass : mass (Set.univ : Set (Label n)) = n * 6^n := by
  have localSum : ∑ j : Color, RepS3.degree j ^ 2 = 6 := by decide
  have words : ∑ w : Word n, degree w ^ 2 = 6^n := by
    rw [← localSum,Fintype.sum_pow]
    simp only [degree,Finset.prod_pow]
  simp [mass,Fintype.sum_prod_type,dim,words]

theorem global_spectral {r : ℕ} (e : Fin r ≃ Label n) :
    (table e).globalFPDim = n * (6:ℝ)^n := by
  rw [FusionTable.globalFPDim,← show (mass (Set.univ : Set (Label n)) : ℝ) =
      ∑ i, (table e).fpDim i ^ 2 by simpa using mass_spectral e Set.univ,global_mass]
  push_cast
  rfl

/-- The positions in s are arbitrary. Every other position has a prescribed label. -/
def cube (g : Fin n) (s : Finset (Fin n)) (v : Word n) : Set (Label n) :=
  {x | x.1 = g ∧ ∀ i, i ∉ s → x.2 i = v i}

omit [NeZero n] in
theorem cube_mass (g : Fin n) (s : Finset (Fin n)) (v : Word n) :
    mass (cube g s v) = 6^s.card * ∏ i ∈ sᶜ, RepS3.degree (v i) ^ 2 := by
  let f (i : Fin n) (j : Color) : ℕ :=
    (if i ∉ s → j = v i then 1 else 0) * RepS3.degree j ^ 2
  have slot (i : Fin n) : ∑ j, f i j = if i ∈ s then 6 else RepS3.degree (v i) ^ 2 := by
    by_cases hi : i ∈ s
    · simpa [f,hi] using (show ∑ j : Color, RepS3.degree j ^ 2 = 6 by decide)
    · simp [f,hi,ite_mul]
  calc
    mass (cube g s v) = ∑ w : Word n, ∏ i, f i (w i) := by
      rw [mass,Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      simp only [cube,Set.mem_ofPred_eq,dim,ite_and]
      rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
      unfold f
      rw [Finset.prod_mul_distrib,prod_pred,Finset.prod_pow]
      simp [degree,ite_mul]
    _ = ∏ i, ∑ j, f i j := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [slot]
      rw [Finset.prod_ite]
      simp [Finset.filter_not]
      rfl

end CatLib.Frobenius.CyclicExample
