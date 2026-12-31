/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:41:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.MovingTuples
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Integral polynomial families on a parameter set

The parameter set can include representation relations or a choice of
word basis. Only the coordinates used in its map to affine space are
allowed in the polynomial expressions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}

abbrev around (x : Ω → I → ℂ) (z : Ω) := Filter.comap x (near (x z))

def Entry (x : Ω → I → ℂ) (f : Ω → ℂ) : Prop :=
  ∃ p : Poly I, ∀ z, atPoint (x z) p = f z

namespace Entry

variable {a b : Ω → ℂ}

theorem coord (i : I) : Entry x (fun z => x z i) :=
  ⟨.X i,fun _ => atPoint_X _ _⟩

theorem zero : Entry x (fun _ => 0) := ⟨0,fun _ => map_zero _⟩
theorem one : Entry x (fun _ => 1) := ⟨1,fun _ => map_one _⟩

theorem add (h : Entry x a) (k : Entry x b) : Entry x (fun z => a z + b z) := by
  obtain ⟨p,u⟩ := h
  obtain ⟨q,v⟩ := k
  exact ⟨p+q,fun z => by rw [map_add,u,v]⟩

theorem sub (h : Entry x a) (k : Entry x b) : Entry x (fun z => a z - b z) := by
  obtain ⟨p,u⟩ := h
  obtain ⟨q,v⟩ := k
  exact ⟨p-q,fun z => by rw [map_sub,u,v]⟩

theorem mul (h : Entry x a) (k : Entry x b) : Entry x (fun z => a z * b z) := by
  obtain ⟨p,u⟩ := h
  obtain ⟨q,v⟩ := k
  exact ⟨p*q,fun z => by rw [map_mul,u,v]⟩

theorem sum [Fintype J] {u : Ω → J → ℂ}
    (h : ∀ i, Entry x (fun z => u z i)) : Entry x (fun z => ∑ i, u z i) := by
  choose p a using h
  exact ⟨∑ i, p i,fun z => by simp only [map_sum,a]⟩

theorem det [Fintype J] [DecidableEq J] {A : Ω → Matrix J J ℂ}
    (h : ∀ i j, Entry x (fun z => A z i j)) : Entry x (fun z => (A z).det) := by
  choose p a using h
  let M : Matrix J J (Poly I) := Matrix.of p
  refine ⟨M.det,fun z => ?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => a i j z)

theorem along (h : Entry x a) {z w : Ω} (s : Specializes (x z) (x w)) (e : a z = 0) :
    a w = 0 := by
  obtain ⟨p,u⟩ := h
  rw [← u]
  exact s _ ((u z).trans e)

theorem survives (h : Entry x a) {z : Ω} (e : a z ≠ 0) :
    ∀ᶠ w in around x z, a w ≠ 0 := by
  obtain ⟨p,u⟩ := h
  rw [eventually_comap]
  exact (near_open (show atPoint (x z) p ≠ 0 by rwa [u])).mono
    (fun _ t w eq => by rwa [← u,eq])

theorem stable (h : Entry x a) (z : Ω) :
    ∀ᶠ w in around x z, a w = 0 ↔ a z = 0 := by
  by_cases e : a z = 0
  · rw [eventually_comap]
    exact (near_specializes (x z)).mono
      (fun _ t w eq => iff_of_true (h.along (eq.symm ▸ t) e) e)
  exact (h.survives e).mono fun _ w => iff_of_false w e

end Entry

end CatLib.Frobenius.Deformation
