/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:00:34 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Multiplier
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # A corrected coefficient for multiplication on normalizer cosets

Multiply in right-translated coordinates, then change representative
by the action on the regular bimodule. Finally use the coordinate (2).
-/

@[expose] public section
namespace CatLib.GelakiNaidu
open Subgroup
variable {G A : Type*} [Group G] [CommGroup A] {H : Subgroup G}
    (ω : G → G → G → A) (ψ : H → H → A)
local notation "N" => normalizer (H : Set G)

def lift (k : H) : N := ⟨k,le_normalizer k.property⟩

def based (x : N) (h t : H) := basedValue ω ψ x h t (conj x h) (conj x t)

def shift (x : N) (h : H) := returnFactor ω ψ x (conj x h)

def regular (k : H) (h : H) := ψ h k / ψ k (conj (lift k) h)

def theta (x y : N) (h : H) := doubleTheta ω h x y

/-- First multiply without changing representative, then translate
the second fibre by k. -/
def correctedBeta (x y : N) (k h : H) :=
  theta ω x y h * theta ω (x*y) (lift k) h * regular ψ k (conj (x*y) h) *
    shift ω ψ (x*y*lift k) h / (shift ω ψ x h * shift ω ψ y (conj x h))

variable {ω ψ} (p : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (s : IsSubgroupAlgebraCochain (fun a b c => (ω a b c)⁻¹) H ψ)
    (u : ψ 1 1 = 1)

theorem right_conj (x : N) (h : H) : rightConjugation x.val h.val = (conj x h).val := by
  simp [rightConjugation,conj_val]

include s in
theorem regular_mul (k h t : H) :
    regular ψ k h * regular ψ k t / regular ψ k (h*t) = based ω ψ (lift k) h t := by
  have e₁ := s h t k
  have e₂ := s h k (conj (lift k) t)
  have e₃ := s k (conj (lift k) h) (conj (lift k) t)
  have sh (a : H) : k * conj (lift k) a = a*k := Subtype.ext (slide (lift k) a)
  rw [sh] at e₂ e₃
  apply Additive.ofMul.injective
  replace e₁ := congrArg Additive.ofMul e₁
  replace e₂ := congrArg Additive.ofMul e₂
  replace e₃ := congrArg Additive.ofMul e₃
  simp only [regular,map_mul,based,basedValue,conjugationCochain,right_conj,
    ofMul_mul,ofMul_inv,ofMul_div] at e₁ e₂ e₃ ⊢
  simp only [lift] at e₁ e₂ e₃ ⊢
  linear_combination (norm := abel) e₂ - e₁ - e₃

include p in
theorem based_mul (x y : N) (h t : H) :
    based ω ψ (x*y) h t = theta ω x y h * theta ω x y t / theta ω x y (h*t) *
      based ω ψ x h t * based ω ψ y (conj x h) (conj x t) := by
  have e := doubleTheta_conjugationCochain p h t x y
  apply Additive.ofMul.injective
  replace e := congrArg Additive.ofMul e
  simp only [based,basedValue,theta,conj_mul,right_conj,Subgroup.coe_mul,
    ofMul_mul,ofMul_div] at e ⊢
  linear_combination (norm := abel) -e

include p n s u

theorem multiplier_eq (x : N) (h t : H) :
    multiplier ω ψ x h t = based ω ψ x h t * (shift ω ψ x h * shift ω ψ x t /
      shift ω ψ x (h*t)) := by
  unfold shift
  rw [map_mul]
  exact multiplier_change p n s u _ _ _ _ _ (slide x h) (slide x t)

/-- Repaired (6), for any choice of representative xy k. -/
theorem corrected_compatible (x y : N) (k : H) :
    Compatible ω ψ x y (x*y*lift k) (correctedBeta ω ψ x y k) := by
  intro h t
  rw [multiplier_eq p n s u,multiplier_eq p n s u,multiplier_eq p n s u,
    based_mul p (x*y),based_mul p x y,← regular_mul s,← map_mul]
  apply Additive.ofMul.injective
  simp only [correctedBeta,map_mul,ofMul_mul,ofMul_div]
  abel

/-- Repaired (7) takes values in Ĥ. -/
def correctedFactor (p : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (s : IsSubgroupAlgebraCochain (fun a b c => (ω a b c)⁻¹) H ψ)
    (u : ψ 1 1 = 1) (x y : N) (k : H) {η₁ η₂ η₃ : H → A}
    (e₁ : Trivializes ω ψ x η₁) (e₂ : Trivializes ω ψ y η₂)
    (e₃ : Trivializes ω ψ (x*y*lift k) η₃) : H →* A :=
  MonoidHom.mk' (factor x (correctedBeta ω ψ x y k) η₁ η₂ η₃)
    ((compatible_iff_character _ _ _ _ _ _ _ _ _ e₁ e₂ e₃).mp (corrected_compatible p n s u x y k))

end CatLib.GelakiNaidu
