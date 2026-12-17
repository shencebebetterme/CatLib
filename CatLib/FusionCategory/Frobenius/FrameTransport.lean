/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:48:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameSemisimple

/-! # Transport of semisimplicity along paths and frame choices -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 650000

variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem semisimple_intertwiner (σ : Representation ℂ H V) (τ : Representation ℂ H W)
    (p : V →ₗ[ℂ] W) (hp : Function.Bijective p) (he : ∀ g v, p (σ g v) = τ g (p v)) :
    σ.IsSemisimpleRepresentation ↔ τ.IsSemisimpleRepresentation := by
  let f := p.intertwiningMap_of_isIntertwiningMap σ τ he
  let u := IntertwiningMap.equivLinearMapAsModule σ τ f
  have hu : Function.Bijective u :=
    τ.asModuleEquiv.symm.bijective.comp (hp.comp σ.asModuleEquiv.bijective)
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  exact u.isSemisimpleModule_iff_of_bijective hu

theorem conjugate_semisimple (ρ : Representation ℂ G V)
    (f k : H →* G) (a : G) (ha : ∀ g, a * f g = k g * a) :
    IsSemisimpleRepresentation (ρ.comp f) ↔ IsSemisimpleRepresentation (ρ.comp k) := by
  apply semisimple_intertwiner _ _ (ρ a)
  · have inv (x : G) (v : V) : ρ x⁻¹ (ρ x v) = v := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
    exact ⟨Function.LeftInverse.injective (inv a),fun v => ⟨ρ a⁻¹ v,by
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]⟩⟩
  · intro g v
    change ρ a (ρ (f g) v) = ρ (k g) (ρ a v)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,ha,map_mul]

end CatLib.Frobenius.Boundary
