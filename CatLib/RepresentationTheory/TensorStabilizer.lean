/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:57:31 +08:00
-/
module

public import CatLib.RepresentationTheory.TangentBilinear
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.RepresentationTheory.Subrepresentation

/-! # The Lie stabilizer of a subspace of a tensor product

For a subrepresentation of a tensor product, its infinitesimal stabilizer
in the product of the two general linear Lie algebras is normalized by the
group. It contains the simultaneous derivatives of the two representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory
open scoped TensorProduct
open FunctionTangent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

local notation "E" => Module.End k V × Module.End k W

/-- The two endomorphism algebras act by the Leibniz rule. -/
def tensorLie : E →ₗ⁅k⁆ Module.End k (V ⊗[k] W) :=
  letI := LieRingModule.compLieHom V (LieHom.fst k (Module.End k V) (Module.End k W))
  letI := LieModule.compLieHom V (LieHom.fst k (Module.End k V) (Module.End k W))
  letI := LieRingModule.compLieHom W (LieHom.snd k (Module.End k V) (Module.End k W))
  letI := LieModule.compLieHom W (LieHom.snd k (Module.End k V) (Module.End k W))
  LieModule.toEnd k E (V ⊗[k] W)

theorem tensorLie_tmul (a : E) (x : V) (y : W) :
    tensorLie a (x ⊗ₜ[k] y) = a.1 x ⊗ₜ[k] y + x ⊗ₜ[k] a.2 y := by
  simp [tensorLie, LieRingModule.compLieHom_apply]

/-- The Lie algebra of pairs whose infinitesimal tensor action preserves a subspace. -/
def tensorStabilizer (S : Submodule k (V ⊗[k] W)) : LieSubalgebra k E where
  carrier := {a | ∀ z ∈ S, tensorLie a z ∈ S}
  zero_mem' := by intro z _; simp
  add_mem' := by
    intro a b ha hb z hz
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (ha z hz) (hb z hz)
  smul_mem' := by
    intro c a ha z hz
    rw [map_smul, LinearMap.smul_apply]
    exact S.smul_mem c (ha z hz)
  lie_mem' := by
    intro a b ha hb z hz
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply]
    exact S.sub_mem (ha _ (hb z hz)) (hb _ (ha z hz))

variable (ρ : Representation k G V) (σ : Representation k G W)
    (U : Subrepresentation (ρ.tprod σ))

/-- Simultaneous conjugation intertwines the action on the tensor product. -/
theorem tensorLie_conj (g : G) (a : E) (z : V ⊗[k] W) :
    tensorLie ((ρ.linHom ρ) g a.1, (σ.linHom σ) g a.2) ((ρ.tprod σ) g z) =
      (ρ.tprod σ) g (tensorLie a z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, tensorLie_tmul,
      Representation.linHom_apply, LinearMap.comp_apply, Representation.inv_self_apply, map_add]

/-- The stabilizer is normalized by the diagonal image of the group. -/
def tensorStabilizer.conjugate (g : G) (a : tensorStabilizer U.toSubmodule) :
    tensorStabilizer U.toSubmodule :=
  ⟨((ρ.linHom ρ) g a.val.1, (σ.linHom σ) g a.val.2), by
    intro z hz
    have h := U.apply_mem_toSubmodule g (a.property _ (U.apply_mem_toSubmodule g⁻¹ hz))
    rw [← tensorLie_conj, Representation.self_inv_apply] at h
    exact h⟩

variable [FiniteDimensional k V] [FiniteDimensional k W]
    {K : Type*} [Field K] [Algebra k K] (t : FunctionTangent k G K) (l : K →ₗ[k] k)

theorem tensorLie_action :
    tensorLie (action ρ t l, action σ t l) = action (ρ.tprod σ) t l := by
  apply TensorProduct.ext'
  intro x y
  exact (tensorLie_tmul _ x y).trans (action_tmul _ _ _ _ _ _).symm

/-- Every pair obtained by differentiating the group action belongs to the stabilizer. -/
def tensorStabilizer.differential : tensorStabilizer U.toSubmodule :=
  ⟨(action ρ t l, action σ t l), by
    intro z hz
    rw [tensorLie_action]
    exact action_mem (ρ.tprod σ) t U.toSubmodule (fun g _ h => U.apply_mem_toSubmodule g h) l z hz⟩

end CatLib.RepresentationTheory
