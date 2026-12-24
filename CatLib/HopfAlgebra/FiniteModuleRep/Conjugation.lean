/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:11:10 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Adjoint
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-! # Fixed vectors of the conjugation action along an algebra map

The convolution equation avoids choosing a decomposition of a triple
coproduct and applies to noncommutative target algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
variable {A : Type u} [Ring A] [Algebra k A]
  (W : FiniteModuleRep k H) (e : W.V ≃ₗ[k] A) (D : H →ₐ[k] A)

/-- The identity `∑ (h₁ • x) D(h₂) = D(h) x`, equivalent to the
conjugation formula by invertibility of `D` for convolution. -/
def IsConjugation : Prop :=
  ∀ x, toConv (e.toLinearMap ∘ₗ W.eval x) * toConv D.toLinearMap =
    toConv (LinearMap.mulRight k (e x) ∘ₗ D.toLinearMap)

namespace IsConjugation

variable {k H}

theorem conv_inverse :
    toConv D.toLinearMap * toConv (D.toLinearMap ∘ₗ antipode k) = 1 :=
  (map_mul D.convPostcomp (toConv LinearMap.id) (toConv (antipode k (A := H)))).symm.trans
    (by rw [LinearMap.id_mul_antipode, map_one])

variable {W e D} (h : IsConjugation k H W e D)
include h

theorem sum (x : W.V) {ι : Type*} (b : H) (r : Repr k b ι) :
    ∑ i ∈ r.index, e (W.ρ (r.left i) x) * D (r.right i) = D b * e x :=
  (r.convMul_apply (toConv (e.toLinearMap ∘ₗ W.eval x)) (toConv D.toLinearMap)).symm.trans
    (congrArg (fun z : WithConv (H →ₗ[k] A) => z b) (h x))

/-- In Sweedler notation the action reads `D(h₁) x D(S h₂)`. -/
theorem action
    (x : W.V) {ι : Type*} (b : H) (r : Repr k b ι) :
    e (W.ρ b x) = ∑ i ∈ r.index, D (r.left i) * e x * D (antipode k (r.right i)) := by
  have t := congrArg (· * toConv (D.toLinearMap ∘ₗ antipode k)) (h x)
  rw [mul_assoc, conv_inverse D, mul_one] at t
  refine (congrArg (fun z : WithConv (H →ₗ[k] A) => z b) t).trans ?_
  exact r.convMul_apply _ _

/-- FGS (64), abstract fixed-point criterion. -/
theorem invariant_iff (x : W.V) :
    (∀ b, W.ρ b x = counit (R := k) b • x) ↔
      e x ∈ Subalgebra.centralizer k (Set.range D) := by
  let c : H →ₗ[k] A := (counit (R := k) (A := H)).smulRight (e x)
  have eq (b : H) : (toConv c * toConv D.toLinearMap) b = e x * D b := by
    let r := ℛ k b
    rw [r.convMul_apply]
    have t := congrArg (fun v => e x * D v) (Coalgebra.sum_counit_smul r)
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm] at t
    simpa only [c, ofConv_toConv, LinearMap.smulRight_apply, smul_mul_assoc,
      AlgHom.toLinearMap_apply] using t
  rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  constructor
  · intro hx b
    have hc : e.toLinearMap ∘ₗ W.eval x = c := by
      ext a
      exact (congrArg e (hx a)).trans (map_smul e _ _)
    rw [← eq, ← hc, h]
    rfl
  · intro hx
    have hc : toConv (e.toLinearMap ∘ₗ W.eval x) * toConv D.toLinearMap =
        toConv c * toConv D.toLinearMap := by
      rw [h]
      apply WithConv.ext
      apply LinearMap.ext
      intro b
      change D b * e x = (toConv c * toConv D.toLinearMap) b
      rw [eq]
      exact hx b
    have t := congrArg (· * toConv (D.toLinearMap ∘ₗ antipode k)) hc
    simp only [mul_assoc, conv_inverse D, mul_one] at t
    intro b
    apply e.injective
    rw [map_smul]
    exact congrArg (fun z : WithConv (H →ₗ[k] A) => z b) t

end IsConjugation

end CatLib.FiniteModuleRep
