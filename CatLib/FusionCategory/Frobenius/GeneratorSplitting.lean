/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:32:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OperatorFamily

/-! # Recovering complements for generators from semisimplicity of a group action -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem of_split_on_generators (ρ : Representation ℂ G V) (S : Set G)
    (T : Set (Module.End ℂ W)) (e : V ≃ₗ[ℂ] W)
    (ss : IsSemisimpleRepresentation (ρ.comp (Subgroup.closure S).subtype))
    (forward : ∀ f ∈ T, ∃ g ∈ Subgroup.closure S, ∀ x, e (ρ g⁻¹ x) = f (e x))
    (backward : ∀ g ∈ S, ∃ f ∈ T, ∀ x, e (ρ g⁻¹ x) = f (e x)) :
    SplitFamily T := by
  intro U hu
  let N := U.map e.symm.toLinearMap
  have en (x : V) : x ∈ N ↔ e x ∈ U := Submodule.mem_map_equiv U
  have stable (g) (hg : g ∈ Subgroup.closure S) (x) : ρ g x ∈ N ↔ x ∈ N := by
    induction hg using Subgroup.closure_induction generalizing x with
    | mem g hg =>
      obtain ⟨f,hf,he⟩ := backward g hg
      have hi (v) : ρ g⁻¹ v ∈ N ↔ v ∈ N := by rw [en,en,he,hu _ hf]
      simpa only [inv_inv] using inverse_mem ρ N g⁻¹ hi x
    | one => rw [map_one,Module.End.one_apply]
    | mul a b _ _ ha hb => rw [map_mul,Module.End.mul_apply,ha,hb]
    | inv a _ ha => exact inverse_mem ρ N a ha x
  let L : Subrepresentation (ρ.comp (Subgroup.closure S).subtype) :=
    ⟨N,fun g _ hv => (stable g.val g.property _).mpr hv⟩
  obtain ⟨P,hp⟩ := exists_isCompl L
  have hc : IsCompl N P.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hp.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hp.sup_eq_top)⟩
  let M := P.toSubmodule.map e.toLinearMap
  have em (x : V) : e x ∈ M ↔ x ∈ P :=
    by simp only [M,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]; rfl
  refine ⟨M,?_,?_⟩
  · intro f hf x
    obtain ⟨g,hg,h⟩ := forward f hf
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [← h,em,em]
    constructor
    · intro hv
      have hh : ρ g (ρ g⁻¹ v) ∈ P := P.apply_mem_toSubmodule ⟨g,hg⟩ hv
      rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at hh
    · exact fun hv => P.apply_mem_toSubmodule (⟨g,hg⟩ : Subgroup.closure S)⁻¹ hv
  · have h := Submodule.isCompl_map e hc
    have eq : N.map e.toLinearMap = U := by
      ext x
      rw [Submodule.mem_map_equiv,en,LinearEquiv.apply_symm_apply]
    rwa [eq] at h

end CatLib.Frobenius.Boundary
