/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:51:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SheetCriterion
public import CatLib.FusionCategory.Frobenius.WordAlgebra
public import CatLib.FusionCategory.Frobenius.GeometricMonodromy

/-! # Determinants of the two regular actions of a periodically generated group. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module Growth Growth.Regular
variable {A V : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}


/-- The elements acting with a common period topologically generate the group. -/
def Periodic (ρ : G →* A) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ S : Subgroup G, IsClosed (S : Set G) →
    (∀ g, ρ g ^ M = 1 → g ∈ S) → ∀ g, g ∈ S

namespace Periodic

variable {ρ : G →* A}

omit [Algebra ℂ A] in
theorem of_orders {B : Type} [Ring B] {τ : G →* B}
    (h : Periodic ρ) (f : ∀ g (M : ℕ), ρ g ^ M = 1 → τ g ^ M = 1) : Periodic τ := by
  obtain ⟨M,m,a⟩ := h
  exact ⟨M,m,fun S c j => a S c fun g hg => j g (f g _ hg)⟩

theorem left (h : Periodic ρ) : Periodic (lhs ρ) :=
  h.of_orders fun _ _ e => left_order e

theorem right (h : Periodic ρ) : Periodic (rhs ρ) :=
  h.of_orders fun _ _ e => right_order e

theorem det [FiniteDimensional ℂ V] {τ : Representation ℂ G V}
    (h : Periodic τ) (c : PlaceContinuous κ.toRingHom τ) (g : G) :
    ‖LinearMap.det (τ g)‖ = 1 := by
  obtain ⟨M,m,a⟩ := h
  let b := LinearMap.det.comp τ
  let S : Subgroup G := {
    carrier := {g | b g ^ M = 1}
    one_mem' := by simp
    mul_mem' := by
      intro p q hp hq
      rw [mem_ofPred_eq,map_mul,mul_pow,show b p ^ M = 1 from hp,
        show b q ^ M = 1 from hq,one_mul]
    inv_mem' := by
      intro p hp
      have i : b p ^ M = 1 := hp
      rw [mem_ofPred_eq,← one_mul (b p⁻¹ ^ M),← i,← mul_pow,← map_mul,
        mul_inv_cancel,map_one,one_pow,i] }
  have closed : IsClosed (S : Set G) := by
    have k : (S : Set G) = {g | κ (LinearMap.det (τ g)) ^ M = 1} := by
      ext g
      change b g ^ M = 1 ↔ κ (b g) ^ M = 1
      rw [← map_pow κ,map_eq_one_iff _ κ.injective]
    rw [k]
    exact isClosed_eq (c.det.pow M) continuous_const
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨M,m,a S closed ?_ g⟩
  intro p hp
  change LinearMap.det (τ p) ^ M = 1
  rw [← map_pow,hp,map_one]

end Periodic

end CatLib.Frobenius.Pencil
