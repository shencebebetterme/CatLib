/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:24:23 +08:00
-/
module

public import CatLib.LinearAlgebra.FramePairing

/-! # Finite tracial Schatten norms

The exponent parameter is `1/p` with zero for the operator norm.
Duality shows that any orthogonal partial-isometry expansion computes
the same norm, including expansions with zero or repeated coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib
open WeightedLp Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I J A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

namespace SingularExpansion
omit [StarModule ℂ A]
variable {x : A} (D : SingularExpansion x)

def coeff (i : D.Index) : ℂ := D.value i

theorem norm_coeff (i : D.Index) : ‖D.coeff i‖ = D.value i :=
  Complex.norm_of_nonneg (D.pos i).le

theorem coeff_ne (i : D.Index) : D.coeff i ≠ 0 := Complex.ofReal_ne_zero.mpr (D.pos i).ne'

theorem combine : D.frame.combine D.coeff = x := D.expand

end SingularExpansion

namespace PartialFrame
variable [Fintype I] [Fintype J] (F : PartialFrame I A) (G : PartialFrame J A)
include ht

theorem lp_eq_of_combine {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f : I → ℂ} {g : J → ℂ} (e : F.combine f = G.combine g) :
    lp (F.mass t) a f = lp (G.mass t) a g := by
  have hw (H : PartialFrame I A) := H.mass_pos ht
  have hv (H : PartialFrame J A) := H.mass_pos ht
  apply le_antisymm
  · apply F.norm_le_of_pairing ht ha (lp_nonneg (hv G) _ _) f
    intro v h
    rw [e]
    exact (G.holder F ht ha g v).trans (mul_le_of_le_one_right (lp_nonneg (hv G) _ _) h)
  apply G.norm_le_of_pairing ht ha (lp_nonneg (hw F) _ _) g
  intro v h
  rw [← e]
  exact (F.holder G ht ha f v).trans (mul_le_of_le_one_right (lp_nonneg (hw F) _ _) h)

end PartialFrame

namespace IsPositiveTrace
variable [FiniteDimensional ℂ A]

def schatten (a : ℝ) (x : A) : ℝ :=
  let D := ht.expansion x
  lp (D.frame.mass t) a D.coeff

theorem schatten_nonneg (a : ℝ) (x : A) : 0 ≤ ht.schatten a x :=
  lp_nonneg ((ht.expansion x).frame.mass_pos ht) _ _

theorem schatten_pos (a : ℝ) {x : A} (n : x ≠ 0) : 0 < ht.schatten a x := by
  apply lp_pos ((ht.expansion x).frame.mass_pos ht) a
  exact fun h => n (by rw [← (ht.expansion x).combine,h,map_zero])

theorem schatten_combine [Fintype I] {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (F : PartialFrame I A) (f : I → ℂ) :
    ht.schatten a (F.combine f) = lp (F.mass t) a f :=
  (ht.expansion (F.combine f)).frame.lp_eq_of_combine ht F ha (ht.expansion _).combine

theorem schatten_star {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : A) :
    ht.schatten a (star x) = ht.schatten a x := by
  let D := ht.expansion x
  conv_lhs => rw [← D.combine,D.frame.star_combine,ht.schatten_combine ha,D.frame.mass_adjoint ht]
  exact lp_congr fun i => norm_star _

theorem holder {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x y : A) :
    ‖t (star x * y)‖ ≤ ht.schatten a x * ht.schatten (1-a) y := by
  let D := ht.expansion x
  let E := ht.expansion y
  conv_lhs => rw [← D.combine,← E.combine]
  exact D.frame.holder E.frame ht ha _ _

theorem holder_mul {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x y : A) :
    ‖t (x * y)‖ ≤ ht.schatten a x * ht.schatten (1-a) y := by
  simpa only [star_star,ht.schatten_star ha] using ht.holder ha (star x) y

theorem schatten_le {a R : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    {x : A} (h : ∀ y, ht.schatten (1-a) y ≤ 1 → ‖t (star x * y)‖ ≤ R) :
    ht.schatten a x ≤ R := by
  let D := ht.expansion x
  apply D.frame.norm_le_of_pairing ht ha hR D.coeff
  intro f hf
  rw [D.combine]
  exact h _ (by rw [ht.schatten_combine ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩]; exact hf)

theorem schatten_le_iff {a R : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (x : A) :
    ht.schatten a x ≤ R ↔ ∀ y, ‖t (star x * y)‖ ≤ R * ht.schatten (1-a) y :=
  ⟨fun h y => (ht.holder ha x y).trans (mul_le_mul_of_nonneg_right h (ht.schatten_nonneg _ _)),
    fun h => ht.schatten_le ha hR fun y k => (h y).trans (mul_le_of_le_one_right hR k)⟩

theorem schatten_le_mul {a R : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    {x : A} (h : ∀ y, ht.schatten (1-a) y ≤ 1 → ‖t (x*y)‖ ≤ R) :
    ht.schatten a x ≤ R := by
  rw [← ht.schatten_star ha]
  exact ht.schatten_le ha hR (fun y hy => by rw [star_star]; exact h y hy)

theorem schatten_add {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x y : A) :
    ht.schatten a (x+y) ≤ ht.schatten a x + ht.schatten a y := by
  apply (ht.schatten_le_iff ha (add_nonneg (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _)) _).mpr
  intro z
  rw [star_add,add_mul,map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ht.holder ha _ _) (ht.holder ha _ _))

theorem schatten_smul {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) (x : A) :
    ht.schatten a (c • x) = ‖c‖ * ht.schatten a x := by
  have le (z : ℂ) (y : A) : ht.schatten a (z • y) ≤ ‖z‖ * ht.schatten a y := by
    apply (ht.schatten_le_iff ha (mul_nonneg (norm_nonneg _) (ht.schatten_nonneg _ _)) _).mpr
    intro v
    rw [star_smul,smul_mul_assoc,map_smul,norm_smul,norm_star,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.holder ha y v) (norm_nonneg _)
  apply le_antisymm (le _ _)
  by_cases n : c = 0
  · rw [n,norm_zero,zero_mul]
    exact ht.schatten_nonneg _ _
  have h := le c⁻¹ (c • x)
  rw [inv_smul_smul₀ n,norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr n)).mp h

theorem schatten_zero {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : ht.schatten a 0 = 0 := by
  simpa only [zero_smul,norm_zero,zero_mul] using ht.schatten_smul ha 0 0

end IsPositiveTrace
end CatLib
