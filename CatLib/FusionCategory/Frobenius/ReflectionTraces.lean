/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:16:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionIndex
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Integral traces of words and changes of generators

Rotate the first letter past the trace to carry out a change of
generators one letter at a time. Only linear combinations over the
algebraic integers are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι κ : Type}

theorem root_integral {z : ℂ} (h : IsOfFinOrder z) : IsIntegral ℤ z := by
  obtain ⟨n,hn,e⟩ := h.exists_pow_eq_one
  exact IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one)

def word (A : ι → End ℂ V) (l : List ι) : End ℂ V := (l.map A).prod

@[simp] theorem word_nil (A : ι → End ℂ V) : word A [] = 1 := rfl

@[simp] theorem word_cons (A : ι → End ℂ V) (i) (l) : word A (i::l) = A i * word A l := rfl

theorem word_last (A : ι → End ℂ V) (l) (i) : word A (l ++ [i]) = word A l * A i := by
  simp [word]

def pair (A T : End ℂ V) (i : Bool) := if i then A else T

def Traces (A : ι → End ℂ V) := ∀ l, IsIntegral ℤ (LinearMap.trace ℂ V (word A l))

theorem Traces.change {A : ι → End ℂ V} (h : Traces A) (B : κ → End ℂ V)
    (e : ∀ j, ∀ f : End ℂ V →ₗ[ℂ] ℂ, IsIntegral ℤ (f 1) →
      (∀ i, IsIntegral ℤ (f (A i))) → IsIntegral ℤ (f (B j))) : Traces B := by
  intro l
  suffices ∀ r, IsIntegral ℤ (LinearMap.trace ℂ V (word B l * word A r)) by
    simpa using this []
  induction l with
  | nil => intro r; simpa using h r
  | cons j l ih =>
    intro r
    rw [word_cons,mul_assoc]
    apply e j ((LinearMap.trace ℂ V).comp (LinearMap.mulRight ℂ (word B l * word A r)))
    · change IsIntegral ℤ (LinearMap.trace ℂ V (1 * _))
      rw [one_mul]
      exact ih r
    · intro i
      change IsIntegral ℤ (LinearMap.trace ℂ V (A i * _))
      rw [LinearMap.trace_mul_comm,mul_assoc,← word_last]
      exact ih _

theorem Traces.scale {A T : End ℂ V} (h : Traces (pair A T))
    {x y : ℂ} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    Traces (pair (x • A) (y • T)) := by
  apply h.change
  intro i f _ a
  cases i
  · change IsIntegral ℤ (f (y • T))
    rw [map_smul,smul_eq_mul]
    exact (root_integral hy).mul (a false)
  · change IsIntegral ℤ (f (x • A))
    rw [map_smul,smul_eq_mul]
    exact (root_integral hx).mul (a true)

namespace Frame
variable {W : Fin 3 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {q : ℂ} (F : Frame V W q)

theorem pair_iff (hq : IsOfFinOrder q) : Traces (pair F.X F.T) ↔ Traces F.D := by
  have e : F.X = 1 + F.D 0 := LinearMap.ext F.X_apply
  have t : F.T = q • 1 - F.D 2 := LinearMap.ext F.T_apply
  have b : F.T = F.X + F.D 1 := LinearMap.ext F.T_split
  constructor
  · intro h
    apply h.change
    intro i f one a
    have x : IsIntegral ℤ (f F.X) := a true
    have y : IsIntegral ℤ (f F.T) := a false
    fin_cases i
    · rw [e,map_add] at x
      simpa using x.sub one
    · rw [b,map_add] at y
      simpa using y.sub x
    · rw [t,map_sub,map_smul,smul_eq_mul] at y
      simpa using ((root_integral hq).mul one).sub y
  · intro h
    apply h.change
    intro i f one a
    cases i
    · change IsIntegral ℤ (f F.T)
      rw [t,map_sub,map_smul,smul_eq_mul]
      exact ((root_integral hq).mul one).sub (a 2)
    · change IsIntegral ℤ (f F.X)
      rw [e,map_add]
      exact one.add (a 0)

end Frame

end CatLib.Frobenius.Reflection
