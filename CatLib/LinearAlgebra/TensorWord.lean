/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:21:56 +08:00
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # Linearising an ordered product

A list specifies an order and parenthesisation for an iterated family of
bilinear maps. When each index occurs exactly once, the iteration factors
through the tensor product, without a symmetry assumption on the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorWord
open PiTensorProduct
open scoped TensorProduct

variable {F J : Type*} [CommSemiring F] {V : J → Type*}
  [∀ j, AddCommMonoid (V j)] [∀ j, Module F (V j)] {W : List J → Type*}
  [∀ l, AddCommMonoid (W l)] [∀ l, Module F (W l)]
  (w : W []) (step : ∀ j l, V j →ₗ[F] W l →ₗ[F] W (j :: l))

def eval : (l : List J) → (∀ j, V j) → W l
  | [], _ => w
  | j :: l, x => step j l (x j) (eval l x)

section
variable [DecidableEq J]

theorem update_outside {i : J} {l : List J} (h : i ∉ l)
    (x : ∀ j, V j) (a : V i) : eval w step l (Function.update x i a) = eval w step l x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [eval,eval,Function.update_of_ne (Ne.symm h.1),ih h.2]

theorem update_inside {i : J} {l : List J} (nd : l.Nodup) (h : i ∈ l) (x : ∀ j, V j) :
    ∃ T : V i →ₗ[F] W l, ∀ a, eval w step l (Function.update x i a) = T a := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons j l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | hi
    · refine ⟨(step i l).flip (eval w step l x),fun a => ?_⟩
      rw [eval,Function.update_self,update_outside w step hn]
      rfl
    · obtain ⟨T,hT⟩ := ih hl hi
      refine ⟨(step j l (x j)).comp T,fun a => ?_⟩
      have ne : j ≠ i := fun e => hn (e ▸ hi)
      rw [eval,Function.update_of_ne ne,hT]
      rfl

end

variable (l : List J) (nd : l.Nodup) (all : ∀ i, i ∈ l)

def multilinear (nd : l.Nodup) (all : ∀ i, i ∈ l) : MultilinearMap F V (W l) where
  toFun := eval w step l
  map_update_add' x i a b := by
    obtain ⟨T,e⟩ := update_inside w step nd (all i) x
    rw [e,e,e,map_add]
  map_update_smul' x i c a := by
    obtain ⟨T,e⟩ := update_inside w step nd (all i) x
    rw [e,e,map_smul]

def linear (nd : l.Nodup) (all : ∀ i, i ∈ l) : (⨂[F] j, V j) →ₗ[F] W l :=
  PiTensorProduct.lift (multilinear w step l nd all)

theorem linear_tprod (x : ∀ j, V j) :
    linear w step l nd all (tprod F x) = eval w step l x := by
  rw [linear,PiTensorProduct.lift.tprod]
  rfl

end CatLib.TensorWord
