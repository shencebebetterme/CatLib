/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:51:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonWalk

/-! # Removing lower degree terms in a trace identity -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

inductive Combination (S : Set (End ℂ V)) : End ℂ V → Prop where
  | mem {X} : X ∈ S → Combination S X
  | one : Combination S 1
  | smul {c : ℂ} {X} : IsIntegral ℤ c → Combination S X → Combination S (c • X)
  | add {X Y} : Combination S X → Combination S Y → Combination S (X+Y)

variable {S : Set (End ℂ V)}

theorem Tests.extend {n : ℕ} (h : Tests S n) : Tests {X | Combination S X} n := by
  suffices ∀ l : List M, (∀ X ∈ l, Combination S X) → ∀ p : List M, (∀ X ∈ p, X ∈ S) →
      p.length + l.length ≤ n → IsIntegral ℤ (tr (p.prod * l.prod)) by
    exact fun l hl len => by simpa using this l hl [] (by simp) (by simpa using len)
  intro l
  induction l with
  | nil => exact fun _ p hp len => by simpa using h p hp (by simpa using len)
  | cons X l ih =>
    intro hl p hp len
    have step := ih (fun Y hY => hl Y (List.mem_cons_of_mem _ hY))
    have hx := hl X List.mem_cons_self
    clear hl
    rw [List.length_cons] at len
    rw [List.prod_cons]
    induction hx with
    | @mem Y m =>
      have t := step (p ++ [Y]) (by simp only [List.mem_append,List.mem_singleton]; grind) (by simp; omega)
      rwa [List.prod_append,List.prod_singleton,mul_assoc] at t
    | one =>
      rw [one_mul]
      exact step p hp (by omega)
    | smul c _ it =>
      rw [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
      exact c.mul it
    | add _ _ a b =>
      rw [add_mul,mul_add,map_add]
      exact a.add b

theorem Tests.truncate (test : Tests S 4) {L R X Y Z : M} (l : L ∈ S) (r : R ∈ S)
    (x : Combination S X) (y : Combination S Y) (z : Combination S Z)
    {a b c : ℂ} (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (ic : IsIntegral ℤ c) :
    IsIntegral ℤ (tr (L * (X + a • 1) * (Y + b • 1) * (Z + c • 1) * R) -
      tr (L * X * Y * Z * R)) := by
  have lower (P Q : M) (hp : Combination S P) (hq : Combination S Q) :
      IsIntegral ℤ (tr (L * P * Q * R)) := by
    simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using
      test.extend [L,P,Q,R] (by
        simp only [List.forall_mem_cons]
        exact ⟨.mem l,hp,hq,.mem r,by simp⟩) (by simp)
  have u : Combination S (Y + b • 1) := .add y (.smul ib .one)
  have v : Combination S (Z + c • 1) := .add z (.smul ic .one)
  have d := ((ia.mul (lower _ _ u v)).add (ib.mul (lower _ _ x v))).add (ic.mul (lower _ _ x y))
  convert d using 1
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul]
  ring

end CatLib.Frobenius.RankOneUpdate
