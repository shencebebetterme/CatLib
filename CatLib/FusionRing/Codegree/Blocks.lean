/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:52:44 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveTrace

/-! # Central blocks of positive traced algebras -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A primitive central idempotent, characterized by its action on central elements. -/
structure Block (p : A) : Prop where
  ne : p ≠ 0
  idem : p*p = p
  comm : ∀ z, p*z = z*p
  simple : ∀ z : A, (∀ a, z*a = a*z) → ∃ c : ℂ, z*p = c • p

/-- The block affords a one-dimensional representation. -/
def LinearBlock (p : A) := ∀ z : A, ∃ c : ℂ, z*p = c • p

namespace Block
variable {p q : A}

theorem absorb (hp : Block p) (hq : Block q) (h : p*q ≠ 0) : p*q = q := by
  obtain ⟨c,hc⟩ := hq.simple p hp.comm
  have e : p*(p*q) = p*q := by rw [← mul_assoc,hp.idem]
  rw [hc,mul_smul_comm] at e
  rw [← hc] at e
  have eq : c = 1 := (smul_left_injective ℂ h) (e.trans (one_smul ℂ _).symm)
  rw [hc,eq,one_smul]

theorem orthogonal (hp : Block p) (hq : Block q) (ne : p ≠ q) : p*q = 0 := by
  by_contra h
  exact ne ((hq.absorb hp (by rwa [hq.comm])).symm.trans ((hq.comm p).trans (hp.absorb hq h)))

theorem transport (hp : Block p) (e : A ≃+* A) (σ : ℂ ≃+* ℂ)
    (sm : ∀ (c : ℂ) (x : A), e (c • x) = σ c • e x) : Block (e p) := by
  refine ⟨fun h => hp.ne (e.injective (h.trans (map_zero e).symm)),by rw [← map_mul,hp.idem],?_,?_⟩
  · intro z
    obtain ⟨a,rfl⟩ := e.surjective z
    rw [← map_mul,← map_mul,hp.comm]
  · intro z hz
    obtain ⟨a,rfl⟩ := e.surjective z
    obtain ⟨c,hc⟩ := hp.simple a fun b => e.injective (by rw [map_mul,map_mul,hz])
    exact ⟨σ c,by rw [← map_mul,hc,sm]⟩

theorem linear_transport (h : LinearBlock p) (e : A ≃+* A) (σ : ℂ ≃+* ℂ)
    (sm : ∀ (c : ℂ) (x : A), e (c • x) = σ c • e x) : LinearBlock (e p) := by
  intro z
  obtain ⟨a,rfl⟩ := e.surjective z
  obtain ⟨c,hc⟩ := h a
  exact ⟨σ c,by rw [← map_mul,hc,sm]⟩

variable {J : Type*} [Fintype J] {v : J → A} (b : ∀ i, Block (v i)) (inj : Function.Injective v)

include b inj in
theorem sum_idem : IsIdempotentElem (∑ i, v i) := by
  unfold IsIdempotentElem
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ ne => (b i).orthogonal (b j) (inj.ne ne.symm)),(b i).idem]

include b inj in
theorem exhaust [StarRing A] [StarModule ℂ A] [FiniteDimensional ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) (unit : t 1 = 1)
    (one : 1 ≤ (∑ i, t (v i)).re) : ∑ i, v i = 1 := by
  by_contra bad
  have h := sum_idem b inj
  obtain ⟨r,hr,e⟩ := ht.positive_of_idempotent h.one_sub (sub_ne_zero.mpr (Ne.symm bad))
  rw [map_sub,unit,map_sum] at e
  have re := congrArg Complex.re e
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re] at re
  linarith

include b in
theorem occurs (hp : Block p) (one : ∑ i, v i = 1) : ∃ i, p = v i := by
  by_contra! ne
  have e : p * ∑ i, v i = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => hp.orthogonal (b i) (ne i)
  rw [one,mul_one] at e
  exact hp.ne e

include b inj in
theorem independent : LinearIndependent ℂ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have e := congrArg (· * v i) h
  rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ ne => by rw [smul_mul_assoc,(b j).orthogonal (b i) (inj.ne ne),smul_zero]),
    smul_mul_assoc,(b i).idem,zero_mul] at e
  exact (smul_eq_zero.mp e).resolve_right (b i).ne

include b inj in
theorem dimension (one : ∑ i, v i = 1) (lin : ∀ i, LinearBlock (v i)) :
    Module.finrank ℂ A = Fintype.card J := by
  have span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    rw [← mul_one x,← one,Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨c,h⟩ := lin i x
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact Module.finrank_eq_card_basis (Module.Basis.mk (independent b inj) span)

include b in
theorem commutative (one : ∑ i, v i = 1) (lin : ∀ i, LinearBlock (v i))
    (x y : A) : x*y = y*x := by
  have e : x = ∑ i, x*v i := by rw [← Finset.mul_sum,one,mul_one]
  rw [e,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨c,h⟩ := lin i x
  rw [h,smul_mul_assoc,(b i).comm,mul_smul_comm]

end Block

end CatLib.Codegree
