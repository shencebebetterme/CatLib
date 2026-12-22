/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:57:35 +08:00
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.Complement

/-! # Double transpositions in the symmetric group on four letters -/

@[expose] public section
noncomputable section
namespace CatLib.FourLetters
open Equiv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev S := Perm (Fin 4)
abbrev A := alternatingGroup (Fin 4)
def X : S := swap 0 1 * swap 2 3
def Y : S := swap 0 2 * swap 1 3
def C : S := swap 1 3 * swap 1 2

theorem xA : X ∈ A := by simp [A,X,show (0 : Fin 4) ≠ 1 by decide,show (2 : Fin 4) ≠ 3 by decide]
theorem yA : Y ∈ A := by simp [A,Y,show (0 : Fin 4) ≠ 2 by decide,show (1 : Fin 4) ≠ 3 by decide]
theorem cA : C ∈ A := by simp [A,C,show (1 : Fin 4) ≠ 3 by decide,show (1 : Fin 4) ≠ 2 by decide]

theorem xx : X*X=1 := by decide
theorem yy : Y*Y=1 := by decide
theorem xy : X*Y=Y*X := by decide
theorem cx : MulAut.conj C X = Y := by decide
theorem cy : MulAut.conj C Y = X*Y := by decide
theorem cz : MulAut.conj C (X*Y) = X := by decide

def V : Subgroup S where
  carrier := {g | g=1 ∨ g=X ∨ g=Y ∨ g=X*Y}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;>
      change _ = 1 ∨ _ = X ∨ _ = Y ∨ _ = X*Y <;> decide
  inv_mem' := by
    rintro _ (rfl|rfl|rfl|rfl) <;> change _ = 1 ∨ _ = X ∨ _ = Y ∨ _ = X*Y <;> decide

theorem mem (g : S) : g ∈ V ↔ g=1 ∨ g=X ∨ g=Y ∨ g=X*Y := Iff.rfl

theorem swap_conj (i j : Fin 4) (g : S) (h : g ∈ V) : MulAut.conj (swap i j) g ∈ V := by
  rw [mem] at h ⊢
  rcases h with rfl|rfl|rfl|rfl <;> fin_cases i <;> fin_cases j <;> decide

instance : V.Normal where
  conj_mem g hg f := by
    change MulAut.conj f g ∈ V
    induction f using Perm.swap_induction_on with
    | one => simpa
    | swap_mul f i j _ ih =>
      rw [map_mul,MulAut.mul_apply]
      exact swap_conj i j _ ih

theorem trans (i : Fin 4) : ∃ g ∈ V, g 0 = i := by
  fin_cases i
  · exact ⟨1,V.one_mem,rfl⟩
  · exact ⟨X,by rw [mem]; simp,rfl⟩
  · exact ⟨Y,by rw [mem]; simp,rfl⟩
  · exact ⟨X*Y,by rw [mem]; simp,rfl⟩

theorem fixes {g : S} (hg : g ∈ V) (e : g 0 = 0) : g = 1 := by
  rcases (mem _).mp hg with rfl|rfl|rfl|rfl <;> first | rfl | revert e; decide

theorem commute {x y : S} (a : x ∈ V) (b : y ∈ V) : x*y=y*x := by
  rcases (mem _).mp a with rfl|rfl|rfl|rfl <;>
    rcases (mem _).mp b with rfl|rfl|rfl|rfl <;> decide

theorem central {g : S} (e : ∀ x ∈ V, g*x=x*g) : g ∈ V := by
  obtain ⟨h,a,b⟩ := trans (g 0)
  suffices g=h by rwa [this]
  apply Equiv.ext
  intro i
  obtain ⟨x,u,rfl⟩ := trans i
  change (g*x) 0 = (h*x) 0
  rw [e x u,commute a u,Perm.mul_apply,Perm.mul_apply,b]

theorem faithful {g : S} (e : ∀ x ∈ V, g*x=x*g) (c : g*C=C*g) : g=1 := by
  rcases (mem _).mp (central e) with rfl|rfl|rfl|rfl <;> first | rfl | revert c; decide

theorem cardS : Nat.card S = 24 := by rw [Nat.card_perm,Nat.card_fin]; rfl
theorem cardA : Nat.card A = 12 := alternatingGroup.card_of_card_eq_four (Nat.card_fin _)
theorem orderC : orderOf C = 3 :=
  orderOf_eq_prime (by decide) (by decide)

end CatLib.FourLetters