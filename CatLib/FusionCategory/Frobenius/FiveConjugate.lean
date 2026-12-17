/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:34:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveCancellation
import Mathlib.Tactic.Group

/-! # Conjugating a pentagon by a color-preserving braid -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w


variable {τ σ N b}

theorem Reads.transfer {z : V} {X Y X' Y' g : Colored r w} {t : ℂ}
    (h : Reads τ σ N b z X' Y' t) (hx : X' * g = g * X) (hy : Y' * g = g * Y) :
    Reads τ σ N b (σ g⁻¹ z) X Y t := by
  obtain ⟨p,k,hk,hk',ht⟩ := h
  refine ⟨p,k*g,?_,?_,?_⟩
  · rw [mul_assoc,← hx,← mul_assoc,hk,mul_assoc]
  · rw [mul_assoc,← hy,← mul_assoc,hk',mul_assoc]
  · rw [map_mul,Module.End.mul_apply,Representation.self_inv_apply]
    exact ht

theorem checkSpace_conjugate {P Q R S T P' Q' R' S' T' g : Colored r w}
    (h : ∀ z, z ∈ checkSpace τ σ N b P Q R S T)
    (hP : P' * g = g * P) (hQ : Q' * g = g * Q) (hR : R' * g = g * R)
    (hS : S' * g = g * S) (hT : T' * g = g * T) :
    ∀ z, z ∈ checkSpace τ σ N b P' Q' R' S' T' := by
  intro z t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
  exact h _ _ _ _ _ _ (h0.transfer hP hQ)
    (h1.transfer hR hQ)
    (h2.transfer hR hS)
    (h3.transfer hT hS)
    (h4.transfer hT hP)

omit [Fintype J] in
theorem Cuts.conjugate_loops (r : ℕ) (w : Fin n → J) (a a' : GroupOn n)
    (he : w ∘ endpointPerm n a = w ∘ endpointPerm n a') :
    ∃ g : Colored r w, ∀ i j, loop r w a' i j * g = g * loop r w a i j := by
  have h : w ∘ endpointPerm n (a' * a⁻¹) = w := by
    rw [map_mul]
    change (w ∘ endpointPerm n a') ∘ endpointPerm n a⁻¹ = w
    rw [← he,map_inv]
    funext i
    simp
  let g : stabilizer w := ⟨_,h⟩
  refine ⟨projection r _ g,?_⟩
  intro i j
  unfold loop send
  simp only [MonoidHom.comp_apply,← map_mul]
  apply congrArg (projection r (stabilizer w))
  apply Subtype.ext
  change a' * (between n i j).val * a'⁻¹ * (a' * a⁻¹) =
    a' * a⁻¹ * (a * (between n i j).val * a⁻¹)
  group

end CatLib.Frobenius.Disk
