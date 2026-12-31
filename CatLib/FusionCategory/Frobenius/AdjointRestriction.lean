/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:05:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RigidCohomology

/-! # Cohomological rigidity under isomorphisms and quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Constituent
open External.Companion (incl)

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

variable {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H]
    {τ : Representation ℂ G W} {q : H →* G}

theorem AdjointRigid.of_pull (s : Surjective q) (h : AdjointRigid (π.comp q)) :
    AdjointRigid π := by
  rw [AdjointRigid,pull_linHom π q] at h
  intro b _
  have a := h (Boundary.restrict b q) (by simp)
  obtain ⟨x,i⟩ := (H1π_eq_zero_iff _).mp a
  refine (H1π_eq_zero_iff _).mpr ⟨x,funext fun g => ?_⟩
  obtain ⟨w,rfl⟩ := s g
  exact congrFun i w

theorem AdjointRigid.change (h : AdjointRigid π) (e : W ≃ₗ[ℂ] V)
    (l : ∀ g x, e (τ g x) = π g (e x)) : AdjointRigid τ := by
  have m (g) (x) : e.symm (π g x) = τ g (e.symm x) := e.injective (by
    rw [l,e.apply_symm_apply,e.apply_symm_apply])
  refine Parabolic.retract h e.conj.toLinearMap e.conj.symm.toLinearMap ?_ ?_
    (fun x => e.conj.symm_apply_apply x)
  · intro g x
    apply LinearMap.ext
    intro v
    change e (τ g (x (τ g⁻¹ (e.symm v)))) = π g (e (x (e.symm (π g⁻¹ v))))
    rw [l,m]
  intro g x
  apply LinearMap.ext
  intro v
  change e.symm (π g (x (π g⁻¹ (e v)))) = τ g (e.symm (x (e (τ g⁻¹ v))))
  rw [m,l]

theorem simple_change (t : τ.IsIrreducible) (e : W ≃ₗ[ℂ] V)
    (l : ∀ g x, e (τ g x) = π g (e x)) : π.IsIrreducible := by
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  have : Nontrivial V := e.injective.nontrivial
  refine (isSimpleOrder_iff _).mpr ⟨⟨⊥,⊤,fun c =>
    (bot_ne_top (α := Submodule ℂ V)) (congrArg Subrepresentation.toSubmodule c)⟩,?_⟩
  intro U
  let T : Subrepresentation τ := {
    toSubmodule := U.toSubmodule.comap e.toLinearMap
    apply_mem_toSubmodule := fun g {v} p => by
      change e (τ g v) ∈ U.toSubmodule
      rw [l]
      exact U.apply_mem_toSubmodule g p }
  rcases eq_bot_or_eq_top T with d|d
  · left
    apply bot_unique
    intro v m
    obtain ⟨x,rfl⟩ := e.surjective v
    have n : x ∈ T := m
    rw [d] at n
    rw [(Submodule.mem_bot ℂ).mp n,map_zero]
    exact Submodule.zero_mem _
  right
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := e.surjective v
  exact (show x ∈ T by rw [d]; trivial)

theorem RigidSummands.of_embedding (h : RigidSummands π) (t : τ.IsIrreducible)
    (i : W →ₗ[ℂ] V) (a : Injective i) (l : ∀ g x, i (τ g x) = π g (i x)) :
    AdjointRigid τ := by
  let U : Subrepresentation π := {
    toSubmodule := LinearMap.range i
    apply_mem_toSubmodule := by
      rintro g _ ⟨x,rfl⟩
      exact ⟨τ g x,l g x⟩ }
  let e : W ≃ₗ[ℂ] U.toSubmodule := LinearEquiv.ofInjective i a
  have m (g) (x) : e (τ g x) = U.toRepresentation g (e x) := Subtype.ext (l g x)
  exact (h U (simple_change t e m)).change e m

end Association

end CatLib.Frobenius.Growth
