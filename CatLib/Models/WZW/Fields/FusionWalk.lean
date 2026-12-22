/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:21:27 +08:00
-/
module

public import CatLib.Models.WZW.Fields.FusionGraph

/-! # Recovering fusion constraints from walks in a generating graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "D" => t.charge k
local notation "N" => t.verlinde k

namespace FusionWalk
variable {n : ℕ} (f : Fin n ≃ Weight t k) (v : Weight t k)

def matrix (f : Fin n ≃ Weight t k) (v : Weight t k) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => mult v (f i) (f j)

theorem commute (a : Weight t k) : Commute (matrix f v) (matrix f a) := by
  change matrix f v * matrix f a = matrix f a * matrix f v
  ext i j
  simp only [Matrix.mul_apply,matrix,Matrix.of_apply]
  have e (x y : Weight t k) : ∑ l, mult x (f i) (f l) * mult y (f l) (f j) =
      ∑ c, mult x y c * mult c (f i) (f j) := by
    simp_rw [mult_comm x y]
    rw [mult_assoc]
    exact Fintype.sum_equiv f _ _ fun _ => rfl
  rw [e,e]
  simp_rw [mult_comm v a]

/-- Return counts at a label recover moments of its adjoint product. -/
theorem moment {G : Matrix (Fin n) (Fin n) ℕ}
    (graph : ∀ i j, mult v (f i) (f j) = G i j) (o : Fin n)
    (ho : f o = O) (a : Fin n) (m : ℕ) :
    ∑ x, (G ^ m) o x * mult (f x) (f a) (f a) = (G ^ m) a a := by
  have eq : matrix f v = G := Matrix.ext graph
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℕ => M o a)
    ((commute f v (f a)).pow_left m).eq
  rw [eq] at h
  simpa only [Matrix.mul_apply,matrix,Matrix.of_apply,ho,mult_comm (f a),
    mult_vacuum,f.injective.eq_iff,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using h

/-- A zero diagonal at every label in a closed subset constrains all
moments at each such label. -/
theorem obstruction {G : Matrix (Fin n) (Fin n) ℕ}
    (graph : ∀ i j, mult v (f i) (f j) = G i j) (o : Fin n)
    (ho : f o = O) (a : Fin n)
    {S : Weight t k → Prop} (s : FusionClosed S) (m : S (f a))
    (h : ∀ r : Fin n → ℕ, r o = 1 → (∀ i, G i i ≠ 0 → r i = 0) →
      (∀ p : ℕ, ∑ i, (G ^ p) o i * r i = (G ^ p) a a) → False) : S v := by
  by_contra ne
  refine h (fun i => mult (f i) (f a) (f a)) (by simp [ho]) ?_
    (moment f v graph o ho a)
  intro i d
  by_contra l
  rw [← graph] at d
  exact ne (s.diagonal (s.diagonal m _ l) _ d)

theorem force {G : Matrix (Fin n) (Fin n) ℕ}
    (graph : ∀ i j, mult v (f i) (f j) = G i j) (o : Fin n)
    (ho : f o = O) (b : Fin n)
    (unit : (G ^ 2) o o = 1)
    (step : ∀ i, i ≠ o → G i i = 0 → 1 < (G ^ 2) i i)
    (row : ∀ i, i ≠ o → G i i = 0 → i ≠ b → (G ^ 2) o i = 0)
    {S : Weight t k → Prop} (s : FusionClosed S) (a : Weight t k)
    (m : S a) (ha : a ≠ O) (ne : ¬S v) : S (f b) := by
  obtain ⟨x,rfl⟩ := f.surjective a
  have d (i) (p : S (f i)) : G i i = 0 := by
    rw [← graph]
    by_contra e
    exact ne (s.diagonal p _ e)
  have pos := step x (fun e => ha (e ▸ ho)) (d x m)
  rw [← moment f v graph o ho] at pos
  by_contra no
  rw [sum_eq_single o] at pos
  · simp [unit,ho] at pos
  · intro i _ u
    by_cases r : mult (f i) (f x) (f x) = 0
    · rw [r,mul_zero]
    have p := s.diagonal m _ r
    rw [row i u (d i p) (fun e => no (e ▸ p)),zero_mul]
  · simp

end FusionWalk
end CatLib.WZW
