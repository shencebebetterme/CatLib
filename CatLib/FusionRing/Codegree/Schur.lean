/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:54:11 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Blocks
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Character duality and the primitive central idempotent -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (ρ : A →ₐ[ℂ] End ℂ V)

def SimpleAction : Prop := ∀ U : Submodule ℂ V, (∀ a v, v ∈ U → ρ a v ∈ U) →
  U = ⊥ ∨ U = ⊤

theorem SimpleAction.scalar (h : SimpleAction ρ) (z : A) (hz : ∀ a, z*a = a*z) :
    ∃ c : ℂ, ρ z = c • 1 := by
  obtain ⟨c,hc⟩ := (ρ z).exists_eigenvalue
  have full : (ρ z).eigenspace c = ⊤ := by
    refine (h _ ?_).resolve_left hc
    intro a v hv
    rw [End.mem_eigenspace_iff,← End.mul_apply,← map_mul,hz,map_mul,End.mul_apply,
      End.mem_eigenspace_iff.mp hv,map_smul]
  refine ⟨c,LinearMap.ext fun v => End.mem_eigenspace_iff.mp ?_⟩
  exact full.ge (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))

omit [FiniteDimensional ℂ V] in
theorem SimpleAction.one (h : SimpleAction ρ) (s : ∀ z : A, ∃ c : ℂ, ρ z = c • 1) :
    finrank ℂ V = 1 := by
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  apply (finrank_eq_one_iff_of_nonzero v hv).mpr
  apply (h _ ?_).resolve_left (by simpa using hv)
  intro a w hw
  obtain ⟨c,hc⟩ := s a
  rw [hc]
  exact Submodule.smul_mem _ c hw

variable [StarRing A] [StarModule ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
    {u : A} (pair : ∀ z, t (u*z) = LinearMap.trace ℂ V (ρ z))

set_option linter.unusedSectionVars false in
include ht in
theorem trace_ext {x y : A} (h : ∀ z, t (x*z) = t (y*z)) : x = y := by
  by_contra ne
  obtain ⟨r,hr,e⟩ := ht.2.2 _ (sub_ne_zero.mpr ne)
  rw [sub_mul,map_sub,h,sub_self] at e
  exact hr.ne' (Complex.ofReal_injective (by simpa using e.symm))

omit [FiniteDimensional ℂ V] [Nontrivial V] in
include ht pair in
theorem character_center (z : A) : u*z = z*u := by
  apply trace_ext ht
  intro y
  rw [mul_assoc,pair,mul_assoc,ht.1 z,mul_assoc,pair,map_mul ρ,map_mul ρ,LinearMap.trace_mul_comm]

omit [FiniteDimensional ℂ V] [Nontrivial V] in
include ht pair in
theorem character_action {z : A} {c : ℂ} (e : ρ z = c • 1) : z*u = c • u := by
  apply trace_ext ht
  intro y
  rw [← character_center ρ ht pair,mul_assoc,pair,map_mul,e,smul_mul_assoc,one_mul,
    map_smul,smul_mul_assoc,map_smul,pair]

include ht pair in
theorem character_block (h : SimpleAction ρ) {f : ℂ}
    (value : LinearMap.trace ℂ V (ρ u) = f * (finrank ℂ V : ℂ)) :
    f ≠ 0 ∧ ∃ p : A, Block p ∧ t p = (finrank ℂ V : ℂ) / f ∧
      (LinearBlock p ↔ finrank ℂ V = 1) := by
  have d : (finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have tu := pair 1
  rw [map_one,mul_one,LinearMap.trace_one] at tu
  have nu : u ≠ 0 := fun e => d (by rw [← tu,e,map_zero])
  have e : ρ u = f • 1 := by
    obtain ⟨c,hc⟩ := h.scalar ρ u (character_center ρ ht pair)
    rw [hc,map_smul,LinearMap.trace_one,smul_eq_mul] at value
    rwa [← mul_right_cancel₀ d value]
  have uu := character_action ρ ht pair e
  have ne : f ≠ 0 := by
    intro hf
    rw [hf,zero_smul] at uu
    apply nu
    apply ht.eq_zero_of_star_mul_self
    apply ht.eq_zero_of_star_mul_self
    rw [star_mul,star_star,← mul_assoc, mul_assoc (star u) u, character_center ρ ht pair (star u),
      mul_assoc, mul_assoc,uu,mul_zero,mul_zero]
  refine ⟨ne,f⁻¹ • u,⟨smul_ne_zero (inv_ne_zero ne) nu,?_,?_,?_⟩,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm,uu,inv_smul_smul₀ ne]
  · intro z
    rw [smul_mul_assoc,mul_smul_comm,character_center ρ ht pair]
  · intro z hz
    obtain ⟨c,hc⟩ := h.scalar ρ z hz
    exact ⟨c,by rw [mul_smul_comm,character_action ρ ht pair hc,smul_comm]⟩
  · rw [map_smul,tu,smul_eq_mul,div_eq_inv_mul]
  · constructor
    · intro line
      apply h.one ρ
      intro z
      obtain ⟨c,hc⟩ := line z
      have b := congrArg ρ hc
      rw [map_mul,map_smul,map_smul,map_smul,e,inv_smul_smul₀ ne,mul_one] at b
      exact ⟨c,b⟩
    · intro dim z
      obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dim (ρ z)
      change ρ z = c • 1 at hc
      exact ⟨c,by rw [mul_smul_comm,character_action ρ ht pair hc,smul_comm]⟩

end CatLib.Codegree
