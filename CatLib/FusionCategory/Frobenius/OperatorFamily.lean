/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:13:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks

/-! # Testing semisimplicity on a family of operators -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Representation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

/-- Invariance in both directions. -/
def Preserved (T : Set (Module.End ℂ V)) (U : Submodule ℂ V) : Prop :=
  ∀ f ∈ T, ∀ x, f x ∈ U ↔ x ∈ U

def SplitFamily (T : Set (Module.End ℂ V)) : Prop :=
  ∀ U, Preserved T U → ∃ W, Preserved T W ∧ IsCompl U W

theorem inverse_mem (ρ : Representation ℂ G V) (U : Submodule ℂ V) (g : G)
    (h : ∀ x, ρ g x ∈ U ↔ x ∈ U) (x : V) : ρ g⁻¹ x ∈ U ↔ x ∈ U := by
  rw [← h (ρ g⁻¹ x),← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem split_on_generators (ρ : Representation ℂ G V) (S : Set G)
    (T : Set (Module.End ℂ W)) (e : V ≃ₗ[ℂ] W) (hs : SplitFamily T)
    (forward : ∀ f ∈ T, ∃ g ∈ Subgroup.closure S, ∀ x, e (ρ g⁻¹ x) = f (e x))
    (backward : ∀ g ∈ S, ∃ f ∈ T, ∀ x, e (ρ g⁻¹ x) = f (e x)) :
    IsSemisimpleRepresentation (ρ.comp (Subgroup.closure S).subtype) := by
  constructor
  intro U
  let M := U.toSubmodule.map e.toLinearMap
  have em (x : V) : e x ∈ M ↔ x ∈ U :=
    by simp only [M,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]; rfl
  have hm : Preserved T M := by
    intro f hf x
    obtain ⟨g,hg,h⟩ := forward f hf
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [← h,em,em]
    constructor
    · intro hv
      have hh : ρ g (ρ g⁻¹ v) ∈ U := U.apply_mem_toSubmodule ⟨g,hg⟩ hv
      rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at hh
    · exact fun hv => U.apply_mem_toSubmodule (⟨g,hg⟩ : Subgroup.closure S)⁻¹ hv
  obtain ⟨M',hm',hc⟩ := hs M hm
  let N := M'.map e.symm.toLinearMap
  have en (x : V) : x ∈ N ↔ e x ∈ M' := Submodule.mem_map_equiv M'
  have stable (g) (hg : g ∈ Subgroup.closure S) (x) : ρ g x ∈ N ↔ x ∈ N := by
    induction hg using Subgroup.closure_induction generalizing x with
    | mem g hg =>
      obtain ⟨f,hf,he⟩ := backward g hg
      have hi (v) : ρ g⁻¹ v ∈ N ↔ v ∈ N := by rw [en,en,he,hm' _ hf]
      simpa only [inv_inv] using inverse_mem ρ N g⁻¹ hi x
    | one => rw [map_one,Module.End.one_apply]
    | mul a b _ _ ha hb => rw [map_mul,Module.End.mul_apply,ha,hb]
    | inv a _ ha => exact inverse_mem ρ N a ha x
  let L : Subrepresentation (ρ.comp (Subgroup.closure S).subtype) :=
    ⟨N,fun g _ hv => (stable g.val g.property _).mpr hv⟩
  have compl : IsCompl U.toSubmodule N := by
    have h := Submodule.isCompl_map e.symm hc
    have eq : M.map e.symm.toLinearMap = U.toSubmodule := by
      ext x
      change x ∈ M.map e.symm.toLinearMap ↔ x ∈ U
      rw [← em x]
      exact Submodule.mem_map_equiv M
    rwa [eq] at h
  exact ⟨L,disjoint_iff.mpr (Subrepresentation.toSubmodule_injective compl.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective compl.sup_eq_top)⟩

end CatLib.Frobenius.Boundary
