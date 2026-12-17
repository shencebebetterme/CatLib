/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:47:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TrivialPadding

/-! # Transfer a cocycle between groups with the same affine image -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.AffineImage
open Constituent Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem simple_of_range {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (irr : ρ.IsIrreducible) {σ : Representation ℂ H V}
    (cover : ∀ g, ∃ k, σ k = ρ g) : σ.IsIrreducible := by
  have ne : (⊥ : Subrepresentation σ) ≠ ⊤ := by
    intro e
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    symm
    apply bot_unique
    intro x hx
    exact (show x ∈ (⊥ : Subrepresentation σ) by rw [e]; exact hx)
  refine { exists_pair_ne := ⟨_,_,ne⟩,eq_bot_or_eq_top := ?_ }
  intro P
  let Q : Subrepresentation ρ := {
    toSubmodule := P.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨k,e⟩ := cover g
      rw [← e]
      exact P.apply_mem_toSubmodule k hv }
  rcases eq_bot_or_eq_top Q with e|e
  · exact Or.inl (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊥ : Subrepresentation ρ) from by rw [e])
  exact Or.inr (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊤ : Subrepresentation ρ) from by rw [e])

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] {B : Rep.{0} ℂ G}

/-- Keep the ambient fiber so the same choice of four-point forms applies. -/
theorem transfer (b : cocycles₁ B) (irr : B.ρ.IsIrreducible)
    (q : H →* Image b) (surj : Function.Surjective q)
    (i : B →ₗ[ℂ] V) (p : V →ₗ[ℂ] B) (ret : ∀ w, p (i w) = w) :
    ∃ (σ : Representation ℂ H V) (_ : σ.IsSemisimpleRepresentation) (c : cocycles₁ (Rep.of σ)),
      ∀ g h, q h = send b g → (∀ v, p (σ h v) = B.ρ g (p v)) ∧ p (c h) = b g := by
  let τ : Representation ℂ H B := (linear b).comp q
  have simple : τ.IsIrreducible := by
    apply simple_of_range irr
    intro g
    obtain ⟨h,e⟩ := surj (send b g)
    exact ⟨h,congrArg (linear b) e⟩
  obtain ⟨σ,ss,incl,proj⟩ := extend_simple τ simple i p ret
  let f := (motion b).comp q
  have act (h : H) (w : B) : f h w = τ h w + f h 0 := affine_formula b (q h) w
  let c : cocycles₁ (Rep.of σ) := ⟨fun h => i (-f h 0),(mem_cocycles₁_iff _).mpr fun g h => by
    change i (-f (g*h) 0) = σ g (i (-f h 0)) + i (-f g 0)
    rw [map_mul,Equiv.Perm.mul_apply,act,neg_add,map_add,incl,map_neg (τ g)]⟩
  refine ⟨σ,ss,c,fun g h e => ⟨fun v => ?_,?_⟩⟩
  · rw [proj]
    change linear b (q h) (p v) = _
    rw [e]; rfl
  change p (i (-motion b (q h) 0)) = _
  rw [ret,e,send_apply,map_zero,zero_sub,neg_neg]

end CatLib.Frobenius.External.AffineImage
