/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:45:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.JimboRMatrix
public import CatLib.BraidGroup.Hecke.Representation

/-! # Jimbo's Hecke action on tensor powers

The braid action factors through the Hecke algebra even at roots of
unity. The proofs use no field assumption and allow empty tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Braid BraidGroup HeckeAlgebra
open TensorPower (adjacentOperator adjacentOperator_comm adjacentOperator_braid)
open scoped TensorProduct
attribute [local instance] invertibleOne
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommRing k] (q : kˣ) (N n : ℕ)

/-- The crossing on the two tensor factors numbered i and i+1. -/
abbrev jimboOperator (i : Fin (n - 1)) : Module.End k (⨂[k]^n (Fin N → k)) :=
  adjacentOperator k (Fin N → k) n i (jimboRMatrix q N)

local notation "T" => jimboOperator q N n
local notation "t" => ((q : k) - ((q⁻¹ : kˣ) : k))

theorem jimboOperator_isUnit (i : Fin (n - 1)) : IsUnit (T i) :=
  (unitOfQuadratic t 1 (T i) (by rw [map_one]; exact adjacent_mul_self (N := N) q i)).isUnit

theorem jimboOperator_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    T i * T j = T j * T i :=
  h.elim (fun a => adjacentOperator_comm i j a _ _)
    (fun a => (adjacentOperator_comm j i a _ _).symm)

theorem jimboOperator_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    T i * T j * T i = T j * T i * T j :=
  adjacentOperator_braid i j h.symm _ (jimboRMatrix_braid q)

private theorem factor_quadratic {A : Type*} [Ring A] [Algebra k A] (x : A)
    (h : x * x = t • x + 1) :
    (x - (q : k) • 1) * (x + ((q⁻¹ : kˣ) : k) • 1) = 0 := by
  rw [sub_mul,mul_add,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,h]
  simp only [smul_add,smul_smul,Units.mul_inv,one_smul,sub_smul]
  abel

theorem jimboOperator_quadratic (i : Fin (n - 1)) :
    (T i - (q : k) • 1) * (T i + ((q⁻¹ : kˣ) : k) • 1) = 0 :=
  factor_quadratic q (T i) (adjacent_mul_self (N := N) q i)

/-- Jimbo's representation, in braid-group normalization. -/
def jimboHecke : HeckeAlgebra k t 1 n →ₐ[k] Module.End k (⨂[k]^n (Fin N → k)) :=
  HeckeAlgebra.lift t 1 T (by intro i; rw [map_one]; exact adjacent_mul_self (N := N) q i)
    (fun i j h => jimboOperator_braid q N n i j h.symm)
    (fun i j h => jimboOperator_comm q N n i j (.inl h))

@[simp] theorem jimboHecke_T (i : Fin (n - 1)) :
    jimboHecke q N n (HeckeAlgebra.T t 1 i) = T i :=
  lift_T _ _ _ _ _ _ _

@[simp] theorem jimboHecke_generator (i : Fin (n - 1)) :
    jimboHecke q N n (braid t 1 n (σ i)) = T i :=
  (congrArg _ (braid_generator t 1 i)).trans (jimboHecke_T q N n i)

/-- The unique Hecke action and its agreement on every braid with any
braid representation having the same crossings. -/
theorem jimboRMatrix_hecke :
    (∃! ρ : HeckeAlgebra k t 1 n →ₐ[k] Module.End k (⨂[k]^n (Fin N → k)),
      ∀ i, ρ (braid t 1 n (σ i)) = T i) ∧
    (∃ β : BraidGroup n →* (Module.End k (⨂[k]^n (Fin N → k)))ˣ,
      ∀ i, (β (σ i)).val = T i) ∧
    ∀ (ρ : HeckeAlgebra k t 1 n →ₐ[k] Module.End k (⨂[k]^n (Fin N → k)))
      (β : BraidGroup n →* (Module.End k (⨂[k]^n (Fin N → k)))ˣ),
      (∀ i, ρ (braid t 1 n (σ i)) = T i) → (∀ i, (β (σ i)).val = T i) →
      ∀ b, (β b).val = ρ (braid t 1 n b) := by
  refine ⟨⟨_, jimboHecke_generator q N n, fun f hf => algHom_ext t 1 fun i => ?_⟩,
    ⟨((jimboHecke q N n).toMonoidHom.comp (braid t 1 n)).toHomUnits,
      jimboHecke_generator q N n⟩, ?_⟩
  · rw [← braid_generator]
    exact (hf i).trans (jimboHecke_generator q N n i).symm
  · intro ρ β hρ hβ b
    have e : β = (ρ.toMonoidHom.comp (braid t 1 n)).toHomUnits :=
      BraidGroup.hom_ext fun i => Units.ext ((hβ i).trans (hρ i).symm)
    exact congrArg Units.val (DFunLike.congr_fun e b)

end CatLib.QuantumGroup
