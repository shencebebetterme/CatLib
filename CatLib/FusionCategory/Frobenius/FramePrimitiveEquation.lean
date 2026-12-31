/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:56:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralFunctions

/-! # The affine fixed-point equation in each Frobenius frame -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Primitive
open Spectrum
variable {G : Type} [Group G] {V H : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] {ρ : Representation ℂ G V} {σ : G →* G}
    {U : End ℂ V} {A : (End ℂ H)ˣ} {B : G → H →ₗ[ℂ] V} {g k x y : G}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ H]

structure System (ρ : Representation ℂ G V) (σ : G →* G) (B : G → H →ₗ[ℂ] V)
    (U : End ℂ V) (A : (End ℂ H)ˣ) : Prop where
  law : ∀ g k h, B (g*k) h = ρ g (B k h) + B g h
  linear : ∀ g, U * ρ g = ρ (σ g) * U
  affine : ∀ g h, U (B g h) = B (σ g) (A.val h)
  separated : Surjective (Spectrum.diff A.val)

def moves (σ : G →* G) (g x y : G) : Prop := g * σ x = y * g

def equation (ρ : Representation ℂ G V) (U : End ℂ V) (A : (End ℂ H)ˣ) (g : G) :
    End ℂ (H →ₗ[ℂ] V) := 1 - change (ρ g * U) A

def origin (ρ : Representation ℂ G V) (B : G → H →ₗ[ℂ] V)
    (U : End ℂ V) (A : (End ℂ H)ˣ) (g : G) : H →ₗ[ℂ] V :=
  Function.invFun (equation ρ U A g) (- B g)

def shifted (ρ : Representation ℂ G V) (B : G → H →ₗ[ℂ] V)
    (U : End ℂ V) (A : (End ℂ H)ˣ) (g x : G) : H →ₗ[ℂ] V :=
  B x - (ρ x).comp (origin ρ B U A g) + origin ρ B U A g

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ H] in
theorem shifted_apply (h : H) : shifted ρ B U A g x h = B x h - ρ x (origin ρ B U A g h) +
    origin ρ B U A g h := rfl

namespace System
variable (s : System ρ σ B U A)
include s

theorem unique (q : radial (ρ g * U) = 1) : Injective (equation ρ U A g) := by
  have n : ¬ (change (ρ g * U) A).HasEigenvalue 1 := fun h =>
    change_outside q s.separated 1 h (show ‖(1 : ℂ)‖ = 1 by simp)
  rw [End.hasEigenvalue_iff,End.eigenspace_def,not_not,one_smul] at n
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z e
  change z - change (ρ g * U) A z = 0 at e
  exact (show z ∈ (⊥ : Submodule ℂ (H →ₗ[ℂ] V)) from by
    rw [← n,LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply,sub_eq_zero]
    exact (sub_eq_zero.mp e).symm)

theorem solved (q : radial (ρ g * U) = 1) :
    equation ρ U A g (origin ρ B U A g) = - B g :=
  Function.rightInverse_invFun (LinearMap.surjective_of_injective (s.unique q)) _

theorem at_origin (q : radial (ρ g * U) = 1) (h : H) :
    ρ g (U (origin ρ B U A g h)) = origin ρ B U A g (A.val h) + B g (A.val h) := by
  have t := DFunLike.congr_fun (s.solved q) (A.val h)
  rw [equation,LinearMap.sub_apply,End.one_apply,LinearMap.sub_apply,change_spec,
    End.mul_apply,LinearMap.neg_apply] at t
  rw [sub_eq_iff_eq_add] at t
  rw [t]; abel

omit [FiniteDimensional ℂ V] in
theorem acts (m : moves σ g x y) (v : V) : ρ g (U (ρ x v)) = ρ y (ρ g (U v)) := by
  rw [← End.mul_apply U,s.linear,End.mul_apply,← End.mul_apply,← map_mul,m,map_mul,
    End.mul_apply]

end System

end Primitive

end CatLib.Frobenius.Growth
