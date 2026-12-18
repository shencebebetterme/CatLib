/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:27:56 +08:00
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.Basic

/-! # Recovering a finite weighted distribution from power sums -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Fintype A] [Fintype B] (f : A → ℂ) (g : B → ℂ)

def mass (u : A → ℂ) (c : ℂ) := ∑ a, if c = f a then u a else 0

theorem sum_mass (u : A → ℂ) (s : Finset ℂ) (hf : ∀ a, f a ∈ s) (j : ℕ) :
    ∑ c : s, mass f u c * c.val ^ j = ∑ a, u a * f a ^ j := by
  simp only [mass,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (⟨_,hf a⟩ : s)]
  · simp
  · intro x _ ne
    exact ite_eq_right (fun e => ne (Subtype.ext e))
  · simp

theorem mass_eq (u : A → ℂ) (v : B → ℂ)
    (h : ∀ j : ℕ, (∑ a, u a * f a ^ j) = ∑ b, v b * g b ^ j) (c : ℂ) :
    mass f u c = mass g v c := by
  let s := insert c (Finset.univ.image f ∪ Finset.univ.image g)
  let e := (Fintype.equivFin s).symm
  let r (i : Fin (Fintype.card s)) := (e i).val
  let d (z : s) := mass f u z - mass g v z
  have z : d ∘ e = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := r)
      (Subtype.val_injective.comp e.injective)
    intro i
    rw [show (∑ j, (d ∘ e) j * r j ^ i.val) = ∑ x : s, d x * x.val ^ i.val from
      e.sum_comp (fun x => d x * x.val ^ i.val)]
    simp only [d,sub_mul,Finset.sum_sub_distrib]
    rw [sum_mass f u s (fun a => by simp [s]),sum_mass g v s (fun b => by simp [s]),h,sub_self]
  let t : s := ⟨c,by simp [s]⟩
  have q : d (e (e.symm t)) = 0 := congrFun z (e.symm t)
  rw [Equiv.apply_symm_apply] at q
  exact sub_eq_zero.mp q

theorem count_eq (h : ∀ j : ℕ, (∑ a, f a ^ j) = ∑ b, g b ^ j) (c : ℂ) :
    (Finset.univ.filter fun a => f a = c).card =
      (Finset.univ.filter fun b => g b = c).card := by
  have e := mass_eq f g (fun _ => 1) (fun _ => 1) (by simpa using h) c
  simpa [mass,← Finset.sum_filter,eq_comm (a := c)] using e

theorem value_match (h : ∀ j : ℕ, (∑ a, f a ^ j) = ∑ b, g b ^ j) (a : A) :
    ∃ b, g b = f a := by
  have e := count_eq f g h (f a)
  have p : 0 < (Finset.univ.filter fun b => g b = f a).card := by
    rw [← e]
    exact Finset.card_pos.mpr ⟨a, by simp⟩
  obtain ⟨b,hb⟩ := Finset.card_pos.mp p
  exact ⟨b,(Finset.mem_filter.mp hb).2⟩

end CatLib.Bicharacter
