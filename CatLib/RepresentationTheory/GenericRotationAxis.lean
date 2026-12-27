/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:18:32 +08:00
-/
module

public import CatLib.GroupTheory.GenericRotations
public import CatLib.LinearAlgebra.AxisPairing
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Detection of periodic tensors for the generic free group action
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix

/-- Matrix action on a product of copies of an extension field,
viewed as linear over the base field. -/
def _root_.Matrix.actionOver (F : Type*) [Field F] {K : Type*} [CommRing K] [Algebra F K]
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι K →+* Module.End F (ι → K) where
  toFun A := (Matrix.toLinAlgEquiv' A).restrictScalars F
  map_one' := by rw [map_one]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' A B := by rw [map_add]; rfl
  map_mul' A B := by rw [map_mul]; rfl

/-- Pair with the axis over an arbitrary ground field. -/
def axisPairingOver (F : Type*) [Field F] {K : Type*} [CommRing K] [Algebra F K]
    (m : ℕ) (g : Matrix (Fin 2) (Fin 2) K) :
    ((Fin m ⊕ Fin m → Fin 2) → K) →ₗ[F] K :=
  (axisPairing m g).restrictScalars F

theorem axisPairingSL_detects {F₀ K F : Type*} [Field F₀] [CommRing K] [Field F]
    [Algebra F₀ K] [Algebra F K] {m N : ℕ} (hK : IsField K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (ht : Transcendental F₀ (Matrix.trace g.1))
    (hN : 0 < N) (s : ℕ) (y : (Fin m ⊕ Fin m → Fin 2) → K)
    (hs : ∀ (σ : Equiv.Perm (Fin m ⊕ Fin m)) o, y (o ∘ σ) = y o)
    (hk : ((Matrix.actionOver F _ (tensorPowerMatrix (Fin m ⊕ Fin m) g.1) ^ N - 1) ^ s) y = 0)
    (ha : axisPairingOver F m g.1 y = 0) : y = 0 := by
  let _ := hK.toField
  refine eq_zero_of_axisPairing_eq_zero _ g.2 ht hN s y hs ?_ ha
  rw [← map_pow,← map_one (Matrix.actionOver F (K := K) (Fin m ⊕ Fin m → Fin 2)),
    ← map_sub,← map_pow] at hk
  exact hk

variable {α : Type*}

/-- Coordinates for tensors of even degree in a two-dimensional space.
The use of two copies of `Fin m` represents the pairing of the factors. -/
abbrev RotationTensor (α : Type*) (m : ℕ) :=
  (Fin m ⊕ Fin m → Fin 2) → RatFunc (RotationField α)

/-- The generic rotation representation on even tensor powers. -/
def rotationAction (α : Type*) (m : ℕ) : FreeGroup α →* Module.End ℂ (RotationTensor α m) where
  toFun γ := Matrix.actionOver ℂ _
    (tensorPowerMatrix (Fin m ⊕ Fin m) (genericRotations γ).1)
  map_one' := by rw [map_one,SpecialLinearGroup.coe_one,tensorPowerMatrix_one,map_one]
  map_mul' γ δ := by rw [map_mul,SpecialLinearGroup.coe_mul,tensorPowerMatrix_mul,map_mul]

/-- Pairing with the axis of the same rotation. -/
def rotationAxis (m : ℕ) (γ : FreeGroup α) :
    RotationTensor α m →ₗ[ℂ] RatFunc (RotationField α) :=
  axisPairingOver ℂ m (genericRotations γ).1

/-- For a nontrivial free word there is no nonzero symmetric tensor in a
generalized fixed space of any positive power annihilated by the axis. -/
theorem rotationAxis_detects {γ : FreeGroup α} (hne : γ ≠ 1) {m N : ℕ} (hN : 0 < N)
    (s : ℕ) (y : RotationTensor α m)
    (hs : ∀ (σ : Equiv.Perm (Fin m ⊕ Fin m)) o, y (o ∘ σ) = y o)
    (hk : ((rotationAction α m γ ^ N - 1) ^ s) y = 0)
    (ha : rotationAxis m γ y = 0) : y = 0 := by
  exact axisPairingSL_detects (F := ℂ) (F₀ := RotationField α) (K := RatFunc (RotationField α))
    (m := m) (N := N) (Field.toIsField _) (genericRotations (α := α) γ)
    (transcendental_trace_genericRotations (w := γ) hne) hN s y hs hk ha

end CatLib
