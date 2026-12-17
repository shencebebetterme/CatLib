/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:33:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MixedOrbit
public import CatLib.FusionCategory.Frobenius.ValuedSpecialization

/-! # Specializing an entire family of basis changes

A ring homomorphism on functions on the parameter space sends the two
matrix inverse identities to inverse identities. The specialized action
on a tuple agrees with the action of these new matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset PlacePermutation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G I S : Type*} {K L : Type*} [Field K] [Field L]
    (φ : (G → K) →+* L)

def scalar : K →+* L := φ.comp (Pi.constRingHom G K)

def specializeMatrix {U V : Type*} (M : G → Matrix U V K) : Matrix U V L :=
  Matrix.of fun i j => φ (fun t => M t i j)

theorem specialize_mul {U V W : Type*} [Fintype V] (M : G → Matrix U V K)
    (N : G → Matrix V W K) :
    specializeMatrix φ (fun t => M t * N t) = specializeMatrix φ M * specializeMatrix φ N := by
  ext i j
  simp only [specializeMatrix, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  congr 1
  funext t
  simp [Finset.sum_apply]

theorem specialize_one {U : Type*} [DecidableEq U] :
    specializeMatrix φ (fun _ => (1 : Matrix U U K)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [specializeMatrix]
    exact map_one φ
  · simp [specializeMatrix, Matrix.one_apply, h]
    exact map_zero φ

def specializeUnit {r : ℕ} (u : G → GL r K) : GL r L where
  val := specializeMatrix φ (fun t => (u t).val)
  inv := specializeMatrix φ (fun t => ((u t)⁻¹).val)
  val_inv := by
    rw [← specialize_mul]
    rw [show (fun t => (u t).val * ((u t)⁻¹).val) = (fun _ => 1) from funext fun t => (u t).val_inv]
    exact specialize_one φ
  inv_val := by
    rw [← specialize_mul]
    rw [show (fun t => ((u t)⁻¹).val * (u t).val) = (fun _ => 1) from funext fun t => (u t).inv_val]
    exact specialize_one φ

variable {d : I → ℕ} (g : G → GroupTuple d K)

def specializeGroup : GroupTuple d L := fun i => specializeUnit φ (fun t => g t i)

theorem specialize_inv :
    specializeGroup φ (fun t => (g t)⁻¹) = (specializeGroup φ g)⁻¹ := by
  funext i
  apply Units.ext
  rfl

variable [Fintype I]

theorem specialize_power (r : I → ℕ) :
    specializeMatrix φ (fun t => tensorPower r (matrices (g t))) =
      tensorPower r (matrices (specializeGroup φ g)) := by
  ext b c
  simp only [tensorPower, specializeMatrix, Matrix.of_apply]
  change φ (fun t => ∏ i, ∏ j, (g t i).val (b i j) (c i j)) =
    ∏ i, ∏ j, φ (fun t => (g t i).val (b i j) (c i j))
  simp only [← map_prod]
  congr 1
  ext t
  simp [Finset.prod_apply]

theorem specialize_act {p q : S → I → ℕ} (x : Entry d p q → K) :
    (fun z => φ (fun t => act p q (g t) x z)) =
      act p q (specializeGroup φ g) (scalar φ ∘ x) := by
  apply part_ext
  intro s
  change specializeMatrix φ (fun t => part (act p q (g t) x) s) = _
  simp only [act, part_change, ← matrices_inv, specialize_mul, specialize_power, specialize_inv]
  rfl

end CatLib.Frobenius.Reynolds
