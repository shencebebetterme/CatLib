/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:37:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinearRelations
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Choose

/-! # Relations after extension to algebraically closed constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Scalars

variable {B S C Ω Γ : Type} [CommRing B] [CommRing S] [Field C] [Field Ω]
    [Algebra C Ω] {i : B →+* C} {e : B →+* S} {j : S →+* Ω}

/-- A family of maps on the common overfield witnessing that the relative
constants are exactly fractions from the base. -/
structure Conjugates (i : B →+* C) (e : B →+* S) (j : S →+* Ω) (Γ : Type) where
  inj : Injective j
  commute : ∀ b, j (e b) = algebraMap C Ω (i b)
  act : Γ → Ω →+* Ω
  onC : Γ → C →+* C
  fixed : ∀ g x, act g (j x) = j x
  compatible : ∀ g c, act g (algebraMap C Ω c) = algebraMap C Ω (onC g c)
  small : ∀ z, (∀ g, onC g z = z) → ∃ a b, i b ≠ 0 ∧ i a = i b * z

namespace Conjugates

variable (D : Conjugates i e j Γ) {I : Type}

theorem denominator (a : I → C) (s : Finset I)
    (h : ∀ l ∈ s, ∀ g, D.onC g (a l) = a l) :
    ∃ b, i b ≠ 0 ∧ ∀ l ∈ s, ∃ u, i u = i b * a l := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert n s _ ih =>
    obtain ⟨u,v,nv,eu⟩ := D.small _ (h n (Finset.mem_insert_self _ _))
    obtain ⟨b,nb,t⟩ := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    refine ⟨v*b,by rw [map_mul]; exact mul_ne_zero nv nb,fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl|m
    · exact ⟨u*b,by rw [map_mul,eu,map_mul,mul_right_comm]⟩
    obtain ⟨w,hw⟩ := t l m
    exact ⟨v*w,by rw [map_mul,hw,map_mul,mul_assoc]⟩

theorem stable (x : I → S) (s : Finset I) (a : I → C)
    (h : lin (j ∘ x) s a = 0) (g : Γ) : lin (j ∘ x) s (D.onC g ∘ a) = 0 := by
  have u := congrArg (D.act g) h
  simpa only [lin,comp_apply,Algebra.smul_def,map_sum,map_mul,map_zero,D.fixed,D.compatible] using u

variable {T : Type} [CommRing T] [Algebra C T]

include D in
theorem integer (f : S →+* T) (commute : ∀ b, f (e b) = algebraMap C T (i b))
    (x : I → S) (s : Finset I) (a : I → B)
    (h : lin (j ∘ x) s (i ∘ a) = 0) : lin (f ∘ x) s (i ∘ a) = 0 := by
  have z : ∑ l ∈ s, e (a l) * x l = 0 := D.inj (by
    simpa only [lin,comp_apply,Algebra.smul_def,map_sum,map_mul,map_zero,D.commute] using h)
  have u := congrArg f z
  simpa only [lin,comp_apply,Algebra.smul_def,map_sum,map_mul,map_zero,commute] using u

include D in
theorem transfer (f : S →+* T) (commute : ∀ b, f (e b) = algebraMap C T (i b))
    (x : I → S) (s : Finset I) (a : I → C)
    (h : lin (j ∘ x) s a = 0) : lin (f ∘ x) s a = 0 := by
  refine descend _ _ D.onC (D.stable x) ?_ s a h
  intro t c hc u
  obtain ⟨b,nb,hb⟩ := D.denominator c t hc
  choose! d hd using hb
  have eq (y : I → T) : lin y t (i ∘ d) = i b • lin y t c := by
    rw [← lin_mul]
    exact Finset.sum_congr rfl fun l m => by simp only [comp_apply,hd l m]
  have eq' : lin (j ∘ x) t (i ∘ d) = 0 := by
    rw [← show lin (j ∘ x) t (fun l => i b * c l) = lin (j ∘ x) t (i ∘ d) from
      Finset.sum_congr rfl fun l m => by simp only [comp_apply,hd l m]]
    rw [lin_mul,u,smul_zero]
  have q := D.integer f commute x t d eq'
  rw [eq] at q
  rw [← inv_smul_smul₀ nb (lin (f ∘ x) t c),q,smul_zero]

end Conjugates
end Scalars

end CatLib.Frobenius.External.Companion.Specialization
