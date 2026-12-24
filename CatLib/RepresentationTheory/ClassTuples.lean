/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:40:06 +08:00
-/
module

public import CatLib.RepresentationTheory.ClassOperators
public import Mathlib.Data.List.OfFn

/-! # Products of elements in prescribed conjugacy classes

Count ordered tuples completing a fixed group element to the identity.
On an irreducible representation, summing an extra factor over a class
multiplies the character by the corresponding central character value.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupCharacter
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {n : ℕ}

def members (g : G) := classMembers (ConjClasses.mk g)

theorem mem_members (g : G) : g ∈ members g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

theorem members_pos (g : G) : 0 < (members g).card :=
  Finset.card_pos.mpr ⟨g,mem_members g⟩

def completions (a : Fin n → G) (x : G) : Finset (Fin n → G) :=
  Finset.univ.filter (fun t => (∀ j, t j ∈ members (a j)) ∧ x * (List.ofFn t).prod = 1)

theorem mem_completions (a t : Fin n → G) (x : G) :
    t ∈ completions a x ↔ (∀ j, t j ∈ members (a j)) ∧ x * (List.ofFn t).prod = 1 :=
  (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

theorem completions_zero (a : Fin 0 → G) (x : G) :
    (completions a x).card = if x = 1 then 1 else 0 := by
  by_cases h : x = 1 <;> simp [completions,h]

theorem completions_succ (a : Fin (n+1) → G) (x : G) :
    (completions a x).card =
      ∑ g ∈ members (a 0), (completions (fun j => a j.succ) (x*g)).card := by
  let b := fun j : Fin n => a j.succ
  have e (s : Finset (Fin n → G)) :
      s.card = ∑ t : Fin n → G, if t ∈ s then (1 : ℕ) else 0 := by simp
  have e' (s : Finset (Fin (n+1) → G)) :
      s.card = ∑ t : Fin (n+1) → G, if t ∈ s then (1 : ℕ) else 0 := by simp
  rw [e',← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => G)),Fintype.sum_prod_type]
  rw [← Finset.sum_filter_of_ne (p := fun g => g ∈ members (a 0))]
  · rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro g hg
    rw [e]
    apply Finset.sum_congr rfl
    intro t _
    change (if (Fin.cons g t : Fin (n+1) → G) ∈ completions a x then _ else _) = _
    simp only [mem_completions,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,hg,true_and,
      List.ofFn_succ,List.prod_cons,mul_assoc]
  · intro g _ h
    by_contra ng
    apply h
    apply Finset.sum_eq_zero
    intro t _
    change (if (Fin.cons g t : Fin (n+1) → G) ∈ completions a x then _ else _) = _
    simp only [mem_completions,Fin.forall_fin_succ,Fin.cons_zero,ng,false_and,ite_false]

variable {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible]

theorem class_character_sum (x g : G) :
    ∑ h ∈ members g, ρ.character (x*h) =
      (members g).card * ρ.character g / ρ.character 1 * ρ.character x := by
  change ∑ h ∈ members g, LinearMap.trace k V (ρ (x*h)) = _
  simp only [map_mul,← map_sum,← Finset.mul_sum,members,class_operator ρ g,
    mul_smul_comm,mul_one,map_smul,smul_eq_mul]
  rfl

end CatLib.FiniteGroupCharacter
