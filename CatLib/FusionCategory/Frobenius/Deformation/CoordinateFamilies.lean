/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:43:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.IntegralFrames

/-! # Polynomial vectors and maps with fixed integral coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable [Axes X] [Axes Y] [Axes Z]
open Axes

def Family (x : Ω → I → ℂ) (v : Ω → X) : Prop :=
  ∀ i, Entry x (fun z => coord i (v z))

namespace Family

variable {u v : Ω → X} {w : Ω → Y}

theorem basis (i : idx X) : Family x (fun _ => vec i) := by
  intro j
  rcases integral j i with h|h
  · simp only [h]; exact Entry.zero
  simp only [h]; exact Entry.one

theorem zero : Family x (fun _ => (0 : X)) := by
  intro j
  simp only [map_zero]
  exact Entry.zero

theorem add (h : Family x u) (k : Family x v) : Family x (fun z => u z + v z) := by
  intro j
  simp only [map_add]
  exact (h j).add (k j)

theorem sub (h : Family x u) (k : Family x v) : Family x (fun z => u z - v z) := by
  intro j
  simp only [map_sub]
  exact (h j).sub (k j)

theorem smul {a : Ω → ℂ} (s : Entry x a) (h : Family x u) :
    Family x (fun z => a z • u z) := by
  intro j
  simp only [map_smul,smul_eq_mul]
  exact s.mul (h j)

theorem sum [Fintype J] {f : Ω → J → X} (h : ∀ i, Family x (fun z => f z i)) :
    Family x (fun z => ∑ i, f z i) := by
  intro j
  simp only [map_sum]
  exact Entry.sum (u := fun z i => coord j (f z i)) (fun i => h i j)

theorem pair (h : Family x u) (k : Family x w) : Family x (fun z => (u z,w z)) := by
  rintro (i|j)
  · exact h i
  exact k j

theorem fst {v : Ω → X × Y} (h : Family x v) : Family x (fun z => (v z).1) :=
  fun i => h (Sum.inl i)

theorem snd {v : Ω → X × Y} (h : Family x v) : Family x (fun z => (v z).2) :=
  fun i => h (Sum.inr i)

theorem pi [Finite J] {f : Ω → J → X} (h : ∀ j, Family x (fun z => f z j)) : Family x f :=
  fun ⟨i,j⟩ => h i j

theorem get [Finite J] {f : Ω → J → X} (h : Family x f) (j : J) :
    Family x (fun z => f z j) := fun i => h (j,i)

theorem fun_iff [Finite J] {f : Ω → J → ℂ} :
    Family x f ↔ ∀ j, Entry x (fun z => f z j) :=
  ⟨fun h j => h (j,()),fun h ⟨i,_⟩ => h i⟩

variable {f : Ω → X →ₗ[ℂ] Y}

theorem linear (h : ∀ i : idx X, Family x (fun z => f z (vec i))) : Family x f :=
  fun ⟨i,j⟩ => h i j

theorem hom (h : ∀ u : Ω → X, Family x u → Family x (fun z => f z (u z))) :
    Family x f := linear fun i => h _ (basis i)

theorem app (h : Family x f) (k : Family x v) : Family x (fun z => f z (v z)) := by
  have e (z) : f z (v z) = ∑ i, coord i (v z) • f z (vec i) := by
    conv => lhs; rw [← total (v z)]
    rw [map_sum]
    simp only [map_smul]
  simp_rw [e]
  refine sum (f := fun z i => coord i (v z) • f z (vec i)) fun i => ?_
  exact smul (k i) (fun j => h (i,j))

theorem rank [FiniteDimensional ℂ X] {a : Ω → L → X}
    (h : ∀ i, Family x (fun z => a z i)) (z) :
    ∀ᶠ w in around x z, finrank ℂ (Submodule.span ℂ (range (a w))) =
      finrank ℂ (Submodule.span ℂ (range (a z))) :=
  rank_stable (c := coord) inj (fun j i => h i j) z

end Family

end CatLib.Frobenius.Deformation
