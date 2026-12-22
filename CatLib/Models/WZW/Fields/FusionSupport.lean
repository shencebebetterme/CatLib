/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:58:38 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Summand

/-! # Fusion supports and adjoint generation on the WZW alcove -/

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

open MonoidalCategory in
def mult (a b c : Weight t k) : ℕ :=
  let M := quantumModel t k
  Module.finrank ℂ (M.line c ⟶ M.line a ⊗ M.line b)

theorem mult_cast (a b c : Weight t k) : (mult a b c : ℂ) = N a b c :=
  (quantumModel_verlinde_finrank t k a b c).symm

theorem mult_ne (a b c : Weight t k) : mult a b c ≠ 0 ↔ N a b c ≠ 0 := by
  rw [← mult_cast,Nat.cast_ne_zero]

theorem mult_assoc (a b c d : Weight t k) :
    ∑ x, mult a b x * mult x c d = ∑ x, mult b c x * mult a x d := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum,Nat.cast_mul,mult_cast,verlinde_assoc]

theorem mult_reciprocity (a b c : Weight t k) : mult a b c = mult (D a) c b := by
  apply Nat.cast_injective (R := ℂ)
  rw [mult_cast,mult_cast,verlinde_duality _ _ (D a),verlinde_charge]

theorem mult_comm (a b c : Weight t k) : mult a b c = mult b a c := by
  apply Nat.cast_injective (R := ℂ)
  rw [mult_cast,mult_cast,verlinde_comm]

theorem mult_diagonal (a b : Weight t k) : mult (D a) a b = mult b a a := by
  rw [mult_reciprocity,charge_charge,mult_comm]

@[simp] theorem mult_vacuum (a b : Weight t k) :
    mult O a b = if a = b then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  simp only [mult_cast,verlinde_vacuum,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero,Nat.cast_one]

theorem support_assoc {a b c d x : Weight t k} (l : mult a b x ≠ 0) (r : mult x c d ≠ 0) :
    ∃ y, mult b c y ≠ 0 ∧ mult a y d ≠ 0 := by
  have h := single_le_sum (f := fun z => mult a b z * mult z c d)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [mult_assoc] at h
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero
    (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (mul_ne_zero l r)) h))
  exact ⟨y,left_ne_zero_of_mul hy,right_ne_zero_of_mul hy⟩

structure FusionClosed (S : Weight t k → Prop) : Prop where
  vacuum : S O
  mul : ∀ {a b c}, mult a b c ≠ 0 → S a → S b → S c
  dual : ∀ {a}, S a → S (D a)

def Diagonal (S : Weight t k → Prop) (a : Weight t k) :=
  ∀ b, mult b a a ≠ 0 → S b

variable {S : Weight t k → Prop}

theorem FusionClosed.diagonal (s : FusionClosed S) {a} (ha : S a) : Diagonal S a :=
  fun b h => s.mul (by rwa [mult_diagonal] : mult (D a) a b ≠ 0) (s.dual ha) ha

theorem FusionClosed.adjoint (s : FusionClosed S) : FusionClosed (Diagonal S) where
  vacuum := s.diagonal s.vacuum
  dual := by
    intro a h b hb
    rw [mult_comm,mult_reciprocity,charge_charge,mult_comm,mult_diagonal] at hb
    exact h _ hb
  mul := by
    intro a b c h ha hb z hz
    rw [mult_comm a b] at h
    have j : mult c (D c) z ≠ 0 := by rwa [mult_comm,mult_diagonal]
    obtain ⟨x,r,u⟩ := support_assoc h j
    have star : mult (D b) (D a) (D c) ≠ 0 := by
      rw [mult_ne,verlinde_charge,← mult_ne]
      exact h
    obtain ⟨y,p,q⟩ := support_assoc star (by rwa [mult_comm] : mult (D c) a x ≠ 0)
    obtain ⟨w,m,n⟩ := support_assoc (by rwa [mult_comm] : mult y (D b) x ≠ 0)
      (by rwa [mult_comm] : mult x b z ≠ 0)
    rw [mult_diagonal] at p m
    exact s.mul n (ha _ p) (hb _ m)

/-- The overlap of diagonal supports counts the endomorphisms of a product. -/
theorem overlap (v a : Weight t k) :
    ∑ z, mult z v v * mult z a a = ∑ x, mult v a x ^ 2 := by
  simp_rw [← mult_diagonal v]
  rw [mult_assoc]
  simp_rw [mult_reciprocity (D v),charge_charge,sq]

theorem common_diagonal {v a x y : Weight t k} (h : x ≠ y)
    (p : mult v a x ≠ 0) (q : mult v a y ≠ 0) :
    ∃ z, z ≠ O ∧ mult z v v ≠ 0 ∧ mult z a a ≠ 0 := by
  by_contra! no
  have one : ∑ z, mult z v v * mult z a a = 1 := by
    rw [sum_eq_single O]
    · simp
    · intro z _ nz
      by_cases hv : mult z v v = 0
      · rw [hv,zero_mul]
      rw [no z nz hv,mul_zero]
    · simp
  rw [overlap] at one
  have le := sum_le_sum_of_subset (f := fun w => mult v a w ^ 2)
    (subset_univ ({x,y} : Finset _))
  rw [one,sum_pair h] at le
  have px : 0 < mult v a x ^ 2 := pow_pos (Nat.pos_of_ne_zero p) _
  have py : 0 < mult v a y ^ 2 := pow_pos (Nat.pos_of_ne_zero q) _
  omega

end CatLib.WZW
