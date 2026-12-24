/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:23:15 +08:00
-/
module

public import CatLib.LinearAlgebra.WeightedDual
public import CatLib.LinearAlgebra.TraceInequalities

/-! # Hölder bounds and dual tests for trace pairings

The absolute values of overlaps of two orthogonal families of partial
isometries form a matrix whose marginals are bounded by the traces
of the source projections. This carries scalar Hölder to the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartialFrame
open Finset WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I J A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (F : PartialFrame I A) (G : PartialFrame J A) {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

def mass (t : A →ₗ[ℂ] ℂ) (i : I) : ℝ := (t (F.source i)).re

include ht in
theorem mass_pos (i : I) : 0 < F.mass t i :=
  (Complex.pos_iff.mp (ht.positive_projection (F.source_projection i) (F.source_nonzero i))).1

include ht in
theorem mass_cast (i : I) : (F.mass t i : ℂ) = t (F.source i) :=
  Complex.ext rfl (Complex.pos_iff.mp
    (ht.positive_projection (F.source_projection i) (F.source_nonzero i))).2

theorem mass_adjoint (ht : IsPositiveTrace t) : F.adjoint.mass t = F.mass t := by
  ext i
  rw [mass,mass,F.adjoint_source,target,source,ht.1]

variable [Fintype I] [Fintype J]

theorem unitary_coefficients {f : I → ℂ} (h : ∀ i, ‖f i‖ = 1) :
    star (F.combine f) * F.combine f = F.initial := by
  rw [F.combine_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,h,
    one_pow,Complex.ofReal_one,one_smul]

def overlap (t : A →ₗ[ℂ] ℂ) (i : I) (j : J) : ℝ := ‖t (star (F.vec i) * G.vec j)‖

include ht

theorem pairing (f g : I → ℂ) :
    t (star (F.combine f) * F.combine g) =
      ∑ i, (F.mass t i : ℂ) * star (f i) * g i := by
  simp only [F.combine_mul,map_sum,map_smul,smul_eq_mul,F.mass_cast ht]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem overlap_row (i : I) : ∑ j, F.overlap G t i j ≤ F.mass t i := by
  let z j := t (star (F.vec i) * G.vec j)
  let f j := star (unitPhase (z j))
  have un : ∀ j, ‖f j‖ = 1 := fun j => by rw [show f j = _ from rfl,norm_star,norm_unitPhase]
  have h := ht.projected_pair (F.partial_iso i)
    (show IsStarProjection (star (G.combine f) * G.combine f) by
      rw [G.unitary_coefficients un]; exact G.initial_projection)
  have e : t (star (F.vec i) * G.combine f) = ((∑ j, ‖z j‖ : ℝ) : ℂ) := by
    simp only [G.combine_eq,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum]
    exact sum_congr rfl fun j _ => star_phase_mul (z j)
  rw [e,Complex.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at h
  exact h

omit [Fintype J] in
theorem overlap_column (j : J) : ∑ i, F.overlap G t i j ≤ G.mass t j := by
  refine le_trans (le_of_eq ?_) (G.overlap_row F ht j)
  refine sum_congr rfl fun i _ => ?_
  rw [overlap,overlap,ht.pair_star (G.vec j),norm_star]

theorem holder {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (f : I → ℂ) (g : J → ℂ) :
    ‖t (star (F.combine f) * G.combine g)‖ ≤ lp (F.mass t) a f * lp (G.mass t) (1-a) g := by
  refine le_trans ?_ (kernel_holder (F.mass_pos ht) (G.mass_pos ht)
    (fun _ _ => norm_nonneg _) (F.overlap_row G ht) (F.overlap_column G ht) ha f g)
  simp only [combine_eq,star_sum,star_smul,sum_mul,map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [mul_sum,map_sum]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => ?_)
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,norm_smul,norm_smul,norm_star]
  ring

theorem norm_le_of_pairing {a R : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    (f : I → ℂ)
    (h : ∀ g, lp (F.mass t) (1-a) g ≤ 1 → ‖t (star (F.combine f) * F.combine g)‖ ≤ R) :
    lp (F.mass t) a f ≤ R := by
  apply norm_le_of_density (F.mass_pos ht) ha.1 ha.2 hR
  intro d hd
  let g (i : I) := unitPhase (f i) * (d i ^ (1-a) : ℝ)
  have q : ∀ i, ‖g i‖ ≤ d i ^ (1-a) := by
    intro i
    simp [g,norm_unitPhase,abs_of_nonneg (Real.rpow_nonneg (hd.1 i) _)]
  have l := h g (lp_le_one (F.mass_pos ht)
    ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩ hd q)
  rw [F.pairing ht] at l
  have e : ∑ i, (F.mass t i : ℂ) * star (f i) * g i =
      ((∑ i, F.mass t i * ‖f i‖ * d i ^ (1-a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    have r := congrArg star (star_phase_mul (f i))
    rw [star_mul,star_star,show star ((‖f i‖ : ℝ) : ℂ) = (‖f i‖ : ℂ) by simp] at r
    rw [Complex.ofReal_mul,Complex.ofReal_mul,← r]
    unfold g
    ring
  rw [e,Complex.norm_of_nonneg (sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (F.mass_pos ht i).le (norm_nonneg _)) (Real.rpow_nonneg (hd.1 i) _))] at l
  exact l

end CatLib.PartialFrame
