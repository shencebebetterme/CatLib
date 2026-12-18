/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:02:48 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Exact

/-! # Linear Galois symmetry from projective congruence and the two modular relations -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup MulAut CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable {B H : Type*} [Group B] [Group H] {N : ℕ} [NeZero N]

theorem conjugation_cube {s t g : B} (st : (s*t)^3 = s^2)
    (σ : B →* B) (left : σ s = g*s) (right : σ s = s*g⁻¹)
    (fixed : σ g = g) {a : ℕ} (power : σ t = t^a)
    (cent : conj g t * (t^(a^2))⁻¹ ∈ center B) :
    (conj g t * (t^(a^2))⁻¹)^3 = 1 := by
  let z := conj g t * (t^(a^2))⁻¹
  have ct : conj g t = z * σ (σ t) := by
    rw [power,map_pow,power,← pow_mul,← sq]
    exact (inv_mul_cancel_right _ _).symm
  have cs : conj g s = σ (σ s) := by
    rw [left,map_mul,fixed,right,conj_apply,mul_assoc]
  have eq := congrArg (conj g) st
  rw [map_pow,map_mul,map_pow,cs,ct,← mul_assoc,mem_center_iff.mp cent (σ (σ s)),mul_assoc,
    ← map_mul,← map_mul] at eq
  have c : Commute z (σ (σ (s*t))) := (mem_center_iff.mp cent _).symm
  rw [c.mul_pow,← map_pow,← map_pow,st,map_pow σ,map_pow] at eq
  exact mul_right_cancel (eq.trans (one_mul _).symm)

theorem projective_diagonal (p : B →* H) (sur : Function.Surjective p)
    (ρ : SL(2,ZMod N) →* H) {s t g : B}
    (hs : ρ (inversion (ZMod N)) = p s) (ht : ρ (upper 1) = p t)
    (σ : B →* B) (stable : ∀ x, p x = 1 → p (σ x) = 1)
    (left : σ s = g*s) (right : σ s = s*g⁻¹)
    {a : ℕ} (power : σ t = t^a)
    (u : (ZMod N)ˣ) (hu : (a : ZMod N) = (u : ZMod N))
    (projective : p (conj g t) = p (t^(a^2))) : ρ (diagonal u) = p g := by
  obtain ⟨j,hj⟩ := sur.hasRightInverse
  let b : {b : B →* H // p.ker ≤ b.ker} := ⟨p.comp σ,fun x hx => stable x hx⟩
  let τ := p.liftOfRightInverse j hj b
  have comm (x : B) : τ (p x) = p (σ x) := p.liftOfRightInverse_comp_apply j hj b x
  have tr : τ (ρ (upper 1)) = ρ (upper (u : ZMod N)) := by
    rw [ht,comm,power,map_pow,← ht,← map_pow,upper_pow,one_mul,hu]
  have rat : τ (ρ (inversion (ZMod N))^2) = ρ (inversion (ZMod N))^2 := by
    rw [hs,map_pow,comm,← map_pow p,← map_pow p]
    congr 1
    rw [sq,sq]
    nth_rw 1 [right]
    rw [left,mul_assoc,inv_mul_cancel_left]
  have eg : τ (ρ (inversion (ZMod N))) * (ρ (inversion (ZMod N)))⁻¹ = p g := by
    rw [hs,comm,left,map_mul,mul_inv_cancel_right]
  have tw : p g * ρ (upper 1) * (p g)⁻¹ = ρ (upper ((u : ZMod N)^2)) := by
    rw [ht,← map_inv,← map_mul,← map_mul,← conj_apply,projective,map_pow,← ht,
      ← map_pow,upper_pow,one_mul,Nat.cast_pow,hu]
  have e := galois_inversion_eq_diagonal_word ρ τ u tr rat (by dsimp only; rw [eg,tw])
  rw [← map_mul,← diagonal_mul_inversion,map_mul] at e
  rw [← eg,e,mul_inv_cancel_right]

theorem linear_symmetry (p : B →* H) (sur : Function.Surjective p)
    (cent : ∀ z, p z = 1 → z ∈ center B) (root : Rooted p)
    (ρ : SL(2,ZMod N) →* H) {s t g : B} (s4 : s^4 = 1) (st : (s*t)^3 = s^2)
    (hs : ρ (inversion (ZMod N)) = p s) (ht : ρ (upper 1) = p t)
    (σ : B →* B) (stable : ∀ x, p x = 1 → p (σ x) = 1)
    (left : σ s = g*s) (right : σ s = s*g⁻¹) (fixed : σ g = g)
    {a : ℕ} (power : σ t = t^a) (ha : ∃ k : ℕ, a^2 = 1+12*k)
    (u : (ZMod N)ˣ) (hu : (a : ZMod N) = (u : ZMod N))
    (projective : p (conj g t) = p (t^(a^2))) : conj g t = σ (σ t) := by
  have cub := conjugation_cube st σ left right fixed power (cent _ (by
    rw [map_mul,map_inv,projective,mul_inv_cancel]))
  have hg := projective_diagonal p sur ρ hs ht σ stable left right power u hu projective
  rw [power,map_pow,power,← pow_mul,← sq]
  exact exact_conjugation p sur cent root ρ s4 st hs ht hg ha (by rw [Nat.cast_pow,hu]) cub

end CatLib.CubicMultiplier
