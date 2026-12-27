/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/QuantumGroup/VermaBraidingTwoStrands
and Lemmas/YangBaxter/GenericVermaPower.
-/
module

public import CatLib.BraidGroup.Words
public import CatLib.LinearAlgebra.TensorPowerSites

/-! # Braid representations on arbitrary tensor powers

The construction does not require a finite-dimensional tensor factor. -/

@[expose] public section
noncomputable section

open scoped TensorProduct
open CatLib.ArtinBraid

namespace TensorPower

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]

/-- Two-site endomorphisms act multiplicatively on adjacent factors. -/
def adjacentHom (n : ℕ) (i : Fin (n - 1)) :
    Module.End k (W ⊗[k] W) →* Module.End k (⨂[k]^n W) where
  toFun := adjacentOperator k W n i
  map_one' := by simp [adjacentOperator, Module.End.one_eq_id]
  map_mul' Y Z := by
    simp only [adjacentOperator, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
    congr 1
    apply TensorProduct.ext'
    intro x y
    simp

variable (X : Module.End k (W ⊗[k] W)) (hX : IsUnit X)
  (hY : (TensorProduct.assoc k W W W).conj (X.rTensor W) * X.lTensor W *
        (TensorProduct.assoc k W W W).conj (X.rTensor W) =
      X.lTensor W * (TensorProduct.assoc k W W W).conj (X.rTensor W) * X.lTensor W)

/-- Braid group action from an invertible solution of the braid equation. -/
def braidAction (n : ℕ) : GroupOn n →* (Module.End k (⨂[k]^n W))ˣ :=
  GroupOn.lift (fun i => Units.map (adjacentHom n i) hX.unit)
    (fun i j h => Units.ext (adjacentOperator_comm i j h X X))
    (fun i j h => Units.ext (adjacentOperator_braid i j h.symm X hY))

@[simp] theorem braidAction_σ (n : ℕ) (i : Fin (n-1)) :
    (braidAction X hX hY n (GroupOn.σ i)).val = adjacentOperator k W n i X := by
  rw [braidAction,GroupOn.lift_σ]
  rfl

end TensorPower

namespace CatLib.ArtinBraid

/-- Intertwining two actions on the standard crossings suffices for every braid. -/
theorem intertwines_of_generator {n : ℕ} {A B G H : Type*} [Group G] [Group H]
    [MulAction G A] [MulAction H B] (ρ : GroupOn n →* G) (τ : GroupOn n →* H) (f : A → B)
    (h : ∀ (i : Fin (n-1)) a, f (ρ (GroupOn.σ i) • a) = τ (GroupOn.σ i) • f a)
    (g : GroupOn n) : ∀ a, f (ρ g • a) = τ g • f a := by
  have hg : g ∈ Subgroup.closure (Set.range (GroupOn.σ : Fin (n-1) → GroupOn n)) := by
    rw [GroupOn.closure_range_σ]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | one => simp
  | mul x y _ _ hx hy => simp only [map_mul,mul_smul,hx,hy,implies_true]
  | inv x _ hx =>
    intro a
    rw [map_inv,map_inv,eq_inv_smul_iff,← hx,smul_inv_smul]

end CatLib.ArtinBraid
end
