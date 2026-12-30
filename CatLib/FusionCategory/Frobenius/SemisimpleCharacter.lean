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

section
variable {K : Type} [Field K] {G U V W : Type} [Group G] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G U} {σ : Representation K G V} {τ : Representation K G W}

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

def assemble (e : (U × W) ≃ₗ[K] V) (ρ : Representation K G U) (τ : Representation K G W) :
    Representation K G V := e.conjRingEquiv.toMonoidHom.comp (ρ.prod τ)

theorem assemble_ss (e : (U × W) ≃ₗ[K] V) (r : ρ.IsSemisimpleRepresentation)
    (t : τ.IsSemisimpleRepresentation) : (assemble e ρ τ).IsSemisimpleRepresentation := by
  let i : ρ.IntertwiningMap (assemble e ρ τ) := {
    toLinearMap := e.toLinearMap.comp (LinearMap.inl K U W)
    isIntertwining' g := by
      refine LinearMap.ext fun x => ?_
      change e (ρ g x,0) = e (ρ.prod τ g (e.symm (e (x,0))))
      rw [e.symm_apply_apply]
      change _ = e (ρ g x,τ g 0)
      rw [map_zero] }
  let j : τ.IntertwiningMap (assemble e ρ τ) := {
    toLinearMap := e.toLinearMap.comp (LinearMap.inr K U W)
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

def join (e : (U × W) ≃ₗ[K] V)
    (F : End K V →ₗ[K] End K U) (H : End K V →ₗ[K] End K W) :
    End K V →ₗ[K] End K V where
  toFun T := e.conj ((F T).prodMap (H T))
  map_add' X Y := by
    rw [map_add,map_add,← map_add e.conj]
    rfl
  map_smul' a T := by
    rw [map_smul,map_smul,RingHom.id_apply,← map_smul e.conj]
    rfl

variable {A B : Submodule K V} (d : IsCompl A B) (σ : Representation K G V)
  (inv : ∀ g, ∀ v ∈ A, σ g v ∈ A)

def block (d : IsCompl A B) (g : G) :=
  (A.projectionOnto B d).comp ((σ g).comp A.subtype)

def inside (inv : ∀ g, ∀ v ∈ A, σ g v ∈ A) : Representation K G A where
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

def outside (inv : ∀ g, ∀ v ∈ A, σ g v ∈ A) : Representation K G B where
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

def projectEnd (d : IsCompl A B) : End K V →ₗ[K] End K A :=
  (LinearMap.compRight K (A.projectionOnto B d)).comp (LinearMap.lcomp K V A.subtype)

theorem block_trace [FiniteDimensional K V] (g : G) :
    LinearMap.trace K A (block σ d g) + LinearMap.trace K B (block σ d.symm g) =
      LinearMap.trace K V (σ g) := by
  unfold block
  conv_lhs =>
    lhs; rw [LinearMap.trace_comp_comm']
  conv_lhs =>
    rhs; rw [LinearMap.trace_comp_comm']
  rw [← map_add,LinearMap.comp_assoc,LinearMap.comp_assoc,
    ← LinearMap.comp_add,Submodule.subtype_comp_projectionOnto_add_eq_id d,LinearMap.comp_id]

theorem assemble_character [FiniteDimensional K U] [FiniteDimensional K W]
    (e : (U × W) ≃ₗ[K] V) (g : G) :
    LinearMap.trace K V (assemble e ρ τ g) =
      LinearMap.trace K U (ρ g) + LinearMap.trace K W (τ g) := by
  change LinearMap.trace K V (e.conj ((ρ g).prodMap (τ g))) = _
  rw [LinearMap.trace_conj',LinearMap.trace_prodMap']

private theorem reduce (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      (π : Representation K G M), finrank K M ≤ n →
    ∃ η : Representation K G M, η.IsSemisimpleRepresentation ∧
      (∃ f : End K M →ₗ[K] End K M, ∀ g, η g = f (π g)) ∧
      ∀ g, LinearMap.trace K M (η g) = LinearMap.trace K M (π g) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ π le
    by_cases ss : π.IsSemisimpleRepresentation
    · exact ⟨π,ss,⟨LinearMap.id,fun _ => rfl⟩,fun _ => rfl⟩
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
    obtain ⟨α,a,⟨f,ca⟩,ea⟩ := ih _ ((Submodule.finrank_lt nt).trans_le le) P
      (inside d π inv) le_rfl
    obtain ⟨β,b,⟨k,cb⟩,eb⟩ := ih _ ((Submodule.finrank_lt nq).trans_le le) Q
      (outside d π inv) le_rfl
    let e := P.prodEquivOfIsCompl Q d
    refine ⟨assemble e α β,assemble_ss e a b,⟨join e (f.comp (projectEnd d))
      (k.comp (projectEnd d.symm)),fun g => ?_⟩,fun g => ?_⟩
    · change e.conj ((α g).prodMap (β g)) = _
      rw [ca,cb]; rfl
    rw [assemble_character,ea,eb]
    exact block_trace d π g

end Diagonal

/-- A semisimple representative can be obtained by a linear map on the
operators, over an arbitrary ground field. -/
theorem linear_semisimplification [FiniteDimensional K V] (π : Representation K G V) :
    ∃ η : Representation K G V, η.IsSemisimpleRepresentation ∧
      (∃ f : End K V →ₗ[K] End K V, ∀ g, η g = f (π g)) ∧
      ∀ g, LinearMap.trace K V (η g) = LinearMap.trace K V (π g) :=
  Diagonal.reduce _ V π le_rfl

end

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}

/-- Semisimplify without changing the character or losing adic continuity. -/
theorem semisimple_character [TopologicalSpace G] [FiniteDimensional ℂ V]
    {L : Type} [NormedField L] {κ : ℂ →+* L} (h : PlaceContinuous κ σ) :
    ∃ η : Representation ℂ G V, η.IsSemisimpleRepresentation ∧ PlaceContinuous κ η ∧
      character η = character σ := by
  obtain ⟨η,ss,⟨f,e⟩,t⟩ := linear_semisimplification σ
  refine ⟨η,ss,?_,funext t⟩
  rw [show ⇑η = fun x => f (σ x) from funext e]
  exact h.map f

end CatLib.Frobenius.External.Companion
