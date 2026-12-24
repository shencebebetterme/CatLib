/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:10:11 +08:00
-/
module

public import CatLib.FusionRing.Codegree.SchurScalar
public import CatLib.FusionRing.BasedRingTrace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Formal codegrees and matrix coefficient orthogonality

Etingof, Nikshych and Ostrik, Lemma 3.1. Averaging a rank-one map
gives a commuting operator. The resulting matrix coefficient sum is
itself rank one, with scalar determined by the character formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ρ : A →+* End F V)
local notation "R" => (fun i => ρ (B.basis i))
local notation "R'" => (fun i => ρ (B.basis (B.dual i)))

private theorem multiply (i j : I) : R i * R j = ∑ k, (B.coeff i j k : F) • R k := by
  rw [← map_mul]
  conv_lhs => rw [← B.basis.sum_repr (B.basis i * B.basis j), map_sum]
  simp only [map_zsmul, PositiveBasis.coeff, Int.cast_smul_eq_zsmul]

private theorem dual_multiply (i j : I) :
    R' i * R j = ∑ k, (B.coeff j k i : F) • R' k := by
  rw [multiply B ρ,← Equiv.sum_comp B.dual]
  simp only [B.coeff_rotate j _ i]

section
variable {W : Type*} [AddCommGroup W] [Module F W] (σ : A →+* End F W)
local notation "S" => (fun i => σ (B.basis i))
local notation "S'" => (fun i => σ (B.basis (B.dual i)))

theorem average_intertwines (T : W →ₗ[F] V) (j : I) :
    R j ∘ₗ (∑ i, R i ∘ₗ T ∘ₗ S' i) = (∑ i, R i ∘ₗ T ∘ₗ S' i) ∘ₗ S j := by
  ext w
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,map_sum]
  have e (i : I) : R j (R i (T (S' i w))) =
      ∑ k, (B.coeff j i k : F) • R k (T (S' i w)) := by
    rw [← End.mul_apply,multiply B ρ]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  simp_rw [e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← End.mul_apply,dual_multiply B σ]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]

/-- Between inequivalent simples the average of every operator vanishes.
There is no restriction on the characteristic of the field here. -/
theorem mixed_average_zero
    (irr : ∀ U : Submodule F V, (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
    (irr' : ∀ U : Submodule F W, (∀ i, ∀ w ∈ U, σ (B.basis i) w ∈ U) → U = ⊥ ∨ U = ⊤)
    (ne : ¬ ∃ e : W ≃ₗ[F] V, ∀ i w, e (S i w) = R i (e w)) (T : W →ₗ[F] V) :
    (∑ i, R i ∘ₗ T ∘ₗ S' i) = 0 := by
  let t := ∑ i, R i ∘ₗ T ∘ₗ S' i
  have h (i : I) (w : W) : t (S i w) = R i (t w) :=
    LinearMap.congr_fun (average_intertwines B ρ σ T i).symm w
  by_contra nz
  have k : LinearMap.ker t = ⊥ := by
    refine (irr' _ ?_).resolve_right (fun e => nz (LinearMap.ker_eq_top.mp e))
    intro i w hw
    rw [LinearMap.mem_ker,h,LinearMap.mem_ker.mp hw,map_zero]
  have r : LinearMap.range t = ⊤ := by
    refine (irr _ ?_).resolve_left (fun e => nz (LinearMap.range_eq_bot.mp e))
    rintro i _ ⟨w,rfl⟩
    exact ⟨_,h i w⟩
  exact ne ⟨LinearEquiv.ofBijective t ⟨LinearMap.ker_eq_bot.mp k,LinearMap.range_eq_top.mp r⟩,h⟩

theorem matrix_orthogonality_ne
    (irr : ∀ U : Submodule F V, (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
    (irr' : ∀ U : Submodule F W, (∀ i, ∀ w ∈ U, σ (B.basis i) w ∈ U) → U = ⊥ ∨ U = ⊤)
    (ne : ¬ ∃ e : W ≃ₗ[F] V, ∀ i w, e (S i w) = R i (e w))
    (v : V) (w : W) (f : Dual F V) (g : Dual F W) :
    ∑ i, f (R i v) * g (S' i w) = 0 := by
  have h := mixed_average_zero B ρ σ irr irr' ne (g.smulRight v)
  have e := congrArg f (LinearMap.congr_fun h w)
  simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smulRight_apply,map_sum,map_smul,
    smul_eq_mul,mul_comm (g _),LinearMap.zero_apply,map_zero] using e

end

theorem average_commutes (T : End F V) (j : I) :
    R j * (∑ i, R i * T * R' i) = (∑ i, R i * T * R' i) * R j :=
  average_intertwines B ρ ρ T j

variable [Nontrivial V] [IsAlgClosed F] (irr : ∀ U : Submodule F V,
    (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
include irr

theorem average_scalar (T : End F V) : ∃ c : F, ∑ i, R i * T * R' i = c • 1 := by
  have := finite_of_simple B ρ irr
  let z := ∑ i, R i * T * R' i
  obtain ⟨c,hc⟩ := z.exists_eigenvalue
  have top : z.eigenspace c = ⊤ := by
    refine (irr _ ?_).resolve_left hc
    intro i v hv
    rw [End.mem_eigenspace_iff, ← End.mul_apply,
      show z * R i = R i * z from (average_commutes B ρ T i).symm,
      End.mul_apply, End.mem_eigenspace_iff.mp hv, map_smul]
  exact ⟨c,LinearMap.ext fun v => End.mem_eigenspace_iff.mp (top.ge Submodule.mem_top)⟩

private theorem matrix_scalar (v : V) (g : Dual F V) :
    ∃ c : F, ∀ (u : V) (f : Dual F V),
      ∑ i, f (R i v) * g (R' i u) = c * f u := by
  obtain ⟨c,e⟩ := average_scalar B ρ irr (g.smulRight v)
  refine ⟨c,fun u f => ?_⟩
  have t := congrArg f (LinearMap.congr_fun e u)
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,End.mul_apply,
    LinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul,End.one_apply,mul_comm (g _)] using t

variable [CharZero F]

/-- A matrix coefficient and its dual basis define a rank-one operator. -/
theorem coefficient_operator (v : V) (f : Dual F V) :
    ∑ i, f (R i v) • R' i = formalOver B ρ • f.smulRight v := by
  have := finite_of_simple B ρ irr
  obtain ⟨w,nw⟩ := exists_ne (0 : V)
  obtain ⟨p,hp⟩ := Projective.exists_dual_eq_one F nw
  let y : V := ∑ i, p (R i v) • R' i w
  have e (g : Dual F V) : ∑ i, g (R i v) • R' i = g.smulRight y := by
    ext u
    apply sub_eq_zero.mp
    apply (forall_dual_apply_eq_zero_iff F _).mp
    intro l
    obtain ⟨c,hc⟩ := matrix_scalar B ρ irr v l
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,y,
      map_sub,map_sum,map_smul,smul_eq_mul,hc,hp,mul_one,mul_comm (g u),sub_self]
  have hy : y = formalOver B ρ • v := by
    apply sub_eq_zero.mp
    apply (forall_dual_apply_eq_zero_iff F _).mp
    intro g
    have t := congrArg (LinearMap.trace F V) (e g)
    have k := congrArg g (LinearMap.congr_fun (schur_action_over B ρ irr) v)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,End.one_apply,map_sum,
      map_smul,smul_eq_mul] at k
    simp only [map_sum,map_smul,smul_eq_mul,LinearMap.trace_smulRight] at t
    rw [map_sub,map_smul,smul_eq_mul,← t,← k]
    simp only [mul_comm (g _),sub_self]
  rw [e,hy]
  ext u
  rw [LinearMap.smulRight_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_comm]

theorem matrix_orthogonality (v w : V) (f g : Dual F V) :
    ∑ i, f (R i v) * g (R' i w) = formalOver B ρ * g v * f w := by
  have t := congrArg g (LinearMap.congr_fun (coefficient_operator B ρ irr v f) w)
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    map_sum,map_smul,smul_eq_mul,mul_assoc,mul_comm (f w)] using t

end CatLib.Codegree
