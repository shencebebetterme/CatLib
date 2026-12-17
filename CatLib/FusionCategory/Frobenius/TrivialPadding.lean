/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:46:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartSplitting

/-! # Extending a simple action to the original fiber by a trivial complement -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem extend_simple (ρ : Representation ℂ G W) (irr : ρ.IsIrreducible)
    (i : W →ₗ[ℂ] V) (p : V →ₗ[ℂ] W) (ret : ∀ w, p (i w) = w) :
    ∃ σ : Representation ℂ G V, σ.IsSemisimpleRepresentation ∧
      (∀ g w, σ g (i w) = i (ρ g w)) ∧ ∀ g v, p (σ g v) = ρ g (p v) := by
  let f (g : G) := (i.comp (ρ g)).comp p + (LinearMap.id - i.comp p)
  have apply (g : G) (v : V) : f g v = i (ρ g (p v)) + (v - i (p v)) := rfl
  have proj (g : G) (v : V) : p (f g v) = ρ g (p v) := by
    rw [apply,map_add,map_sub,ret,ret,sub_self,add_zero]
  let σ : Representation ℂ G V := {
    toFun := f
    map_one' := LinearMap.ext fun v => by
      rw [apply,map_one,End.one_apply,add_sub_cancel]
      rfl
    map_mul' g h := LinearMap.ext fun v => by
      rw [End.mul_apply,apply,apply g,proj,apply,map_mul,End.mul_apply]
      abel }
  have incl (g : G) (w : W) : σ g (i w) = i (ρ g w) := by
    change f g (i w) = _
    rw [apply,ret,sub_self,add_zero]
  refine ⟨σ,?_,incl,proj⟩
  constructor
  intro X
  let Y : Subrepresentation ρ := {
    toSubmodule := X.toSubmodule.comap i
    apply_mem_toSubmodule := by
      intro g w hw
      change i (ρ g w) ∈ X
      rw [← incl]
      exact X.apply_mem_toSubmodule g hw }
  suffices ∃ L : Submodule ℂ V, IsCompl L X.toSubmodule ∧
      ∀ g v, v ∈ L → σ g v ∈ L by
    obtain ⟨L,h,stable⟩ := this
    exact ⟨⟨L,fun g _ => stable g _⟩,
      disjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.symm.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective h.symm.sup_eq_top)⟩
  rcases eq_bot_or_eq_top Y with bot|top
  · have d : Disjoint (LinearMap.range i) X.toSubmodule := by
      rw [disjoint_iff,eq_bot_iff]
      rintro _ ⟨⟨w,rfl⟩,hw⟩
      have z : w ∈ Y.toSubmodule := hw
      rw [bot] at z
      rw [show w = 0 from z,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨L,sub,h⟩ := d.exists_isCompl
    refine ⟨L,h,fun g v hv => ?_⟩
    exact L.add_mem (sub ⟨_,rfl⟩) (L.sub_mem hv (sub ⟨_,rfl⟩))
  have d : Codisjoint (LinearMap.ker p) X.toSubmodule := by
    rw [codisjoint_iff,eq_top_iff]
    intro v _
    have h : p v ∈ Y.toSubmodule := by rw [top]; trivial
    exact Submodule.mem_sup.mpr ⟨v - i (p v),by rw [LinearMap.mem_ker,map_sub,ret,sub_self],
      i (p v),h,sub_add_cancel _ _⟩
  obtain ⟨L,sub,h⟩ := d.exists_isCompl
  refine ⟨L,h,fun g v hv => ?_⟩
  change f g v ∈ L
  rw [apply,show p v = 0 from sub hv,map_zero,map_zero,zero_add,sub_zero]
  exact hv

end CatLib.Frobenius.Constituent
