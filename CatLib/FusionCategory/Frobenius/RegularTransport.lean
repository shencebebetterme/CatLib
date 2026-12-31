/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:52:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodicGeneration

/-! # Frobenius on the regular representation and its inner translates. -/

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


variable {ρ : G →* A} {σ : G →* G}

/-- A linear change of the image algebra taking the given group elements
to their Frobenius transforms. No splitting is used in this condition. -/
structure Transport (ρ : G →* A) (σ : G →* G) (u : End ℂ (imageAlgebra ρ)) : Prop where
  on_points : ∀ g, u (point ρ g) = point ρ (σ g)
  det : ‖LinearMap.det u‖ = 1

omit [TopologicalSpace G] in
theorem eq_on_points {W : Type} [AddCommGroup W] [Module ℂ W]
    {a b : imageAlgebra ρ →ₗ[ℂ] W} (h : ∀ g, a (point ρ g) = b (point ρ g)) :
    a = b := by
  have all : LinearMap.ker (a-b) = ⊤ :=
    full (ρ := ρ) _ (fun g => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h g)))
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp all)

namespace Transport
variable {u : End ℂ (imageAlgebra ρ)}

omit [TopologicalSpace G] in
theorem fixes (t : Transport ρ σ u) : u 1 = 1 := by
  simpa using t.on_points 1

omit [TopologicalSpace G] in
theorem intertwines (t : Transport ρ σ u) (g : G) :
    u * lhs ρ g = lhs ρ (σ g) * u := by
  apply eq_on_points
  intro h
  rw [End.mul_apply,End.mul_apply,t.on_points]
  change u (point ρ g * point ρ h) = point ρ (σ g) * point ρ (σ h)
  rw [← map_mul,t.on_points,map_mul,map_mul]

omit [TopologicalSpace G] in
theorem iterate (t : Transport ρ σ u) (k : ℕ) :
    Transport ρ (power σ k) (u^k) := by
  constructor
  · intro g
    induction k with
    | zero => rw [pow_zero,power_zero]; rfl
    | succ k ih => rw [pow_succ',End.mul_apply,ih,t.on_points,power_succ]
  rw [map_pow,norm_pow,t.det,one_pow]

variable [FiniteDimensional ℂ A] [IsTopologicalGroup G]

theorem inner (t : Transport ρ σ u) (c : PlaceContinuous κ.toRingHom ρ)
    (h : Periodic ρ) (v : G) :
    Transport ρ ((MulAut.conj v).toMonoidHom.comp σ) (lhs ρ v * rhs ρ v * u) := by
  constructor
  · intro g
    rw [End.mul_apply,t.on_points]
    change point ρ v * (point ρ (σ g) * point ρ v⁻¹) = point ρ (v * σ g * v⁻¹)
    rw [map_mul,map_mul,mul_assoc]
  rw [map_mul,map_mul,norm_mul,norm_mul,h.left.det (left_continuous c),
    h.right.det (right_continuous c),t.det,one_mul,one_mul]

theorem regular {D : Chart x G} [IsTopologicalGroup F] {α : F →* F}
    (t : Transport ρ σ u) (c : PlaceContinuous κ.toRingHom ρ) (h : Periodic ρ)
    (a : Avoids κ p (D.action (lhs ρ))) (w : D.Compatible α σ) (s : Surjective α)
    (j : ∀ k : ℕ, 0 < k → Chart.Test κ p x (power α k)) :
    (lhs ρ).IsSemisimpleRepresentation := by
  refine w.splitting s j (left_continuous c) a (h.left.det (left_continuous c))
    (left_spanning ρ) ?_
  intro k _ v
  have e := (t.iterate k).inner c h v
  exact ⟨_,e.fixes,e.det,e.intertwines⟩

end Transport

end CatLib.Frobenius.Pencil
