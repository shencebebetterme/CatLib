/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:02:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceOperators
public import Mathlib.LinearAlgebra.Projection

/-! # Continuous semisimplification at a coefficient place

A continuous representation has a continuous semisimple representative
of the same character on the same vector space. We split an invariant
subspace linearly and keep the two diagonal blocks. Only linear
operations on the original coefficients enter the construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Representation
open scoped MonoidAlgebra

variable {G U V W : Type} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G U} {σ : Representation ℂ G V} {τ : Representation ℂ G W}

namespace Diagonal

set_option backward.isDefEq.respectTransparency false

theorem semisimple_of_sum (r : ρ.IsSemisimpleRepresentation) (t : τ.IsSemisimpleRepresentation)
    (i : ρ.IntertwiningMap σ) (j : τ.IntertwiningMap σ)
    (sp : ∀ v : V, ∃ u w, i u + j w = v) : σ.IsSemisimpleRepresentation := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp r
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).mp t
  let I := IntertwiningMap.equivLinearMapAsModule ρ σ i
  let J := IntertwiningMap.equivLinearMapAsModule τ σ j
  have top : LinearMap.range I ⊔ LinearMap.range J = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨u,w,h⟩ := sp v
    exact Submodule.mem_sup.mpr ⟨_,⟨u,rfl⟩,_,⟨w,rfl⟩,h⟩
  have ss := IsSemisimpleModule.sup (IsSemisimpleModule.range I) (IsSemisimpleModule.range J)
  rw [top] at ss
  exact (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mpr
    (IsSemisimpleModule.congr Submodule.topEquiv.symm)

def assemble (e : (U × W) ≃ₗ[ℂ] V) (ρ : Representation ℂ G U) (τ : Representation ℂ G W) :
    Representation ℂ G V := e.conjRingEquiv.toMonoidHom.comp (ρ.prod τ)

theorem assemble_ss (e : (U × W) ≃ₗ[ℂ] V) (r : ρ.IsSemisimpleRepresentation)
    (t : τ.IsSemisimpleRepresentation) : (assemble e ρ τ).IsSemisimpleRepresentation := by
  let i : ρ.IntertwiningMap (assemble e ρ τ) := {
    toLinearMap := e.toLinearMap.comp (LinearMap.inl ℂ U W)
    isIntertwining' g := by
      refine LinearMap.ext fun x => ?_
      change e (ρ g x,0) = e (ρ.prod τ g (e.symm (e (x,0))))
      rw [e.symm_apply_apply]
      change _ = e (ρ g x,τ g 0)
      rw [map_zero] }
  let j : τ.IntertwiningMap (assemble e ρ τ) := {
    toLinearMap := e.toLinearMap.comp (LinearMap.inr ℂ U W)
    isIntertwining' g := by
      refine LinearMap.ext fun x => ?_
      change e (0,τ g x) = e (ρ.prod τ g (e.symm (e (0,x))))
      rw [e.symm_apply_apply]
      change _ = e (ρ g 0,τ g x)
      rw [map_zero] }
  apply semisimple_of_sum r t i j
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
  refine ⟨x,y,?_⟩
  change e (x,0) + e (0,y) = e (x,y)
  rw [← map_add,Prod.mk_add_mk,zero_add,add_zero]

variable [TopologicalSpace G] {L : Type} [NormedField L] {κ : ℂ →+* L}

theorem assemble_cont [FiniteDimensional ℂ V] (e : (U × W) ≃ₗ[ℂ] V)
    (r : PlaceContinuous κ ρ) (t : PlaceContinuous κ τ) :
    PlaceContinuous κ (assemble e ρ τ) := by
  apply PlaceContinuous.operator
  intro v
  let x := e.symm v
  have h₁ := (r.map (LinearMap.applyₗ x.1)).map (LinearMap.inl ℂ U W)
  have h₂ := (t.map (LinearMap.applyₗ x.2)).map (LinearMap.inr ℂ U W)
  have h := (h₁.add h₂).map e.toLinearMap
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using! h

variable {A B : Submodule ℂ V} (d : IsCompl A B) (σ : Representation ℂ G V)
  (inv : ∀ g, ∀ v ∈ A, σ g v ∈ A)

def block (d : IsCompl A B) (g : G) :=
  (A.projectionOnto B d).comp ((σ g).comp A.subtype)

def inside (inv : ∀ g, ∀ v ∈ A, σ g v ∈ A) : Representation ℂ G A where
  toFun := block σ d
  map_one' := by
    refine LinearMap.ext fun v => ?_
    change A.projectionOnto B d (σ 1 v) = v
    rw [map_one,End.one_apply,Submodule.projectionOnto_apply_left]
  map_mul' g k := by
    refine LinearMap.ext fun v => ?_
    change A.projectionOnto B d (σ (g*k) v) =
      A.projectionOnto B d (σ g (A.projectionOnto B d (σ k v)))
    rw [map_mul,End.mul_apply,Submodule.projectionOnto_apply_of_mem_left d (inv k v v.2)]

def outside (inv : ∀ g, ∀ v ∈ A, σ g v ∈ A) : Representation ℂ G B where
  toFun := block σ d.symm
  map_one' := by
    refine LinearMap.ext fun v => ?_
    change B.projectionOnto A d.symm (σ 1 v) = v
    rw [map_one,End.one_apply,Submodule.projectionOnto_apply_left]
  map_mul' g k := by
    refine LinearMap.ext fun v => ?_
    change B.projectionOnto A d.symm (σ (g*k) v) =
      B.projectionOnto A d.symm (σ g (B.projectionOnto A d.symm (σ k v)))
    rw [map_mul,End.mul_apply]
    conv_lhs => rw [← Submodule.projection_add_projection_eq_self d (σ k v),
      map_add,map_add,Submodule.projection_apply]
    rw [Submodule.projectionOnto_apply_of_mem_right d.symm
      (inv g _ (A.projectionOnto B d (σ k v)).2),zero_add]
    rfl

theorem block_cont [FiniteDimensional ℂ V] (d : IsCompl A B) (h : PlaceContinuous κ σ) :
    PlaceContinuous κ (block σ d) := by
  apply PlaceContinuous.operator
  intro x
  exact (h.map (LinearMap.applyₗ x.val)).map (A.projectionOnto B d)

omit [TopologicalSpace G] in
theorem block_trace [FiniteDimensional ℂ V] (g : G) :
    LinearMap.trace ℂ A (block σ d g) + LinearMap.trace ℂ B (block σ d.symm g) =
      character σ g := by
  unfold block character
  conv_lhs =>
    lhs; rw [LinearMap.trace_comp_comm']
  conv_lhs =>
    rhs; rw [LinearMap.trace_comp_comm']
  rw [← map_add,LinearMap.comp_assoc,LinearMap.comp_assoc,
    ← LinearMap.comp_add,Submodule.subtype_comp_projectionOnto_add_eq_id d,LinearMap.comp_id]

omit [TopologicalSpace G] in
theorem assemble_character [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (e : (U × W) ≃ₗ[ℂ] V) (g : G) :
    character (assemble e ρ τ) g = character ρ g + character τ g := by
  change LinearMap.trace ℂ V (e.conj ((ρ g).prodMap (τ g))) = _
  rw [LinearMap.trace_conj',LinearMap.trace_prodMap']
  rfl

private theorem reduce (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (π : Representation ℂ G M), finrank ℂ M ≤ n → PlaceContinuous κ π →
    ∃ η : Representation ℂ G M, η.IsSemisimpleRepresentation ∧ PlaceContinuous κ η ∧
      character η = character π := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ π le c
    by_cases ss : π.IsSemisimpleRepresentation
    · exact ⟨π,ss,c,rfl⟩
    obtain ⟨R,hb,ht⟩ : ∃ R : Subrepresentation π, R ≠ ⊥ ∧ R ≠ ⊤ := by
      by_contra! h
      apply ss
      constructor
      intro R
      by_cases e : R = ⊥
      · rw [e]; exact ⟨_,isCompl_bot_top⟩
      rw [h R e]; exact ⟨_,isCompl_bot_top.symm⟩
    let P := R.toSubmodule
    have nb : P ≠ ⊥ := fun e => hb (Subrepresentation.toSubmodule_injective e)
    have nt : P ≠ ⊤ := fun e => ht (Subrepresentation.toSubmodule_injective e)
    obtain ⟨Q,d⟩ := exists_isCompl P
    have nq : Q ≠ ⊤ := fun e => nb (eq_bot_of_isCompl_top (e ▸ d))
    have inv : ∀ g, ∀ v ∈ P, π g v ∈ P := fun g _ hv => R.apply_mem_toSubmodule g hv
    obtain ⟨α,a,ca,ea⟩ := ih _ ((Submodule.finrank_lt nt).trans_le le) P
      (inside d π inv) le_rfl (block_cont π d c)
    obtain ⟨β,b,cb,eb⟩ := ih _ ((Submodule.finrank_lt nq).trans_le le) Q
      (outside d π inv) le_rfl (block_cont π d.symm c)
    let e := P.prodEquivOfIsCompl Q d
    refine ⟨assemble e α β,assemble_ss e a b,assemble_cont e ca cb,funext fun g => ?_⟩
    rw [assemble_character,ea,eb]
    exact block_trace d π g

end Diagonal

/-- Semisimplify without changing the character or losing adic continuity. -/
theorem semisimple_character [TopologicalSpace G] [FiniteDimensional ℂ V]
    {L : Type} [NormedField L] {κ : ℂ →+* L} (h : PlaceContinuous κ σ) :
    ∃ η : Representation ℂ G V, η.IsSemisimpleRepresentation ∧ PlaceContinuous κ η ∧
      character η = character σ :=
  Diagonal.reduce _ V σ le_rfl h

end CatLib.Frobenius.External.Companion
