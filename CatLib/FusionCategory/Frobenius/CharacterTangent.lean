/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:53:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineTriangle
public import Mathlib.LinearAlgebra.Trace

/-! # Infinitesimal variations of a periodic rigid system

The logarithmic derivative of a variation of a representation is an
endomorphism cocycle. A fixed local power gives a zero period. Parabolic
rigidity then forces the variation to be a commutator, killing every trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External

open Module groupCohomology
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ G V} {S : Set G}

structure Variation (ρ : Representation ℂ G V) where
  δ : G → End ℂ V
  mul : ∀ g h, δ (g*h) = δ g * ρ h + ρ g * δ h

namespace Variation
variable (d : Variation ρ)

def logarithm : cocycles₁ (Rep.of (ρ.linHom ρ)) := by
  refine ⟨fun g => d.δ g * ρ g⁻¹, (mem_cocycles₁_iff _).mpr ?_⟩
  intro g h
  change d.δ (g*h) * ρ (g*h)⁻¹ =
    ρ g * (d.δ h * ρ h⁻¹) * ρ g⁻¹ + d.δ g * ρ g⁻¹
  rw [d.mul,mul_inv_rev,map_mul,add_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (ρ h),← map_mul,mul_inv_cancel,map_one,one_mul,add_comm]

theorem inner (rig : Parabolic S (Rep.of (ρ.linHom ρ)))
    (localZero : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ d.δ (g^r) = 0) :
    ∃ x : End ℂ V, ∀ g, d.δ g = ρ g * x - x * ρ g := by
  have z := rig d.logarithm fun g hg => by
    obtain ⟨r,hr,h⟩ := localZero g hg
    apply AffineTriangle.exact_at _ hr
    change d.δ (g^r) * ρ (g^r)⁻¹ = 0
    rw [h,zero_mul]
  obtain ⟨x,hx⟩ := (H1π_eq_zero_iff d.logarithm).mp z
  refine ⟨x,fun g => ?_⟩
  have eq : ρ g * x * ρ g⁻¹ - x = d.δ g * ρ g⁻¹ := congrFun hx g
  have h := congrArg (· * ρ g) eq
  rw [sub_mul,mul_assoc,mul_assoc (d.δ g),← map_mul,inv_mul_cancel,map_one,mul_one,mul_one] at h
  exact h.symm

theorem trace_zero [FiniteDimensional ℂ V] (rig : Parabolic S (Rep.of (ρ.linHom ρ)))
    (localZero : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ d.δ (g^r) = 0) (g : G) :
    LinearMap.trace ℂ V (d.δ g) = 0 := by
  obtain ⟨x,h⟩ := d.inner rig localZero
  rw [h,map_sub,LinearMap.trace_mul_comm,sub_self]

end Variation
end CatLib.Frobenius.External
