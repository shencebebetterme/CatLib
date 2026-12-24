/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:22:16 +08:00
-/
module

public import CatLib.FusionRing.Analysis.GroupShifts

/-! # Involutions and the obstruction to a bishift

With weights at least one, a two-element coset of unit weights
still minimizes the uncertainty product. Its difference must also
have unit weight for it to be a bishift (Question 6.15).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.FiniteGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local irreducible] IsPositiveTrace.rangeProj IsPositiveTrace.size IsPositiveTrace.schatten
variable {G : Type*} [Group G] [Fintype G] (w : (fusion G).Weights) {i : G}
local notation "P" => w.bialgebra
local notation "B" => basis G

theorem dimension_one (j : G) : (P).fusionBasis.dimension j = 1 := by
  have u : star ((P).atom j) * (P).atom j = 1 := by
    rw [atom_product,inv_mul_cancel]
    exact (P).atom_unit
  have t : (1 : Carrier G) ≠ 0 := by
    intro z
    have a := (P).trace_one
    rw [z,map_zero] at a
    exact zero_ne_one a
  have n : (P).atom j ≠ 0 := fun z => t (by rw [← u,z,mul_zero])
  rw [← (P).atom_op,(P).trace_positive.schatten_partial (by rw [mul_assoc,u,mul_one])
    n (by simp),Real.rpow_zero]

theorem bound_iff_weights : (P).transform.Bound 1 ↔ ∀ j, 1 ≤ w.value j := by
  rw [(P).fourier_bound_iff]
  simp_rw [dimension_one,one_mul,w.bialgebra_weight]

theorem intrinsic_iff (j : G) : j ∈ (P).standardAtoms ↔ w.value j = 1 := by
  change (P).fusionBasis.dimension j = (P).weight j ↔ _
  rw [dimension_one,w.bialgebra_weight,eq_comm]

theorem weighted_point {j : G} (e : w.value j = 1) :
    (P).fourier (point j) = B j := by
  rw [(P).fourier_point,w.bialgebra_weight,e,Complex.ofReal_one,one_smul,w.bialgebra_atom]
  rfl

theorem coset_image_of_weights {j : G} (a : w.value j = 1) (b : w.value (i*j) = 1) :
    (P).fourier (coset i j) = (standard G).fourier (coset i j) := by
  rw [coset,map_add,map_add,weighted_point w a,weighted_point w b,fourier_point,fourier_point]

theorem coset_minimal (n : i ≠ 1) (e : i*i = 1) {j : G}
    (a : w.value j = 1) (b : w.value (i*j) = 1) :
    (P).Minimizer (coset i j) := by
  have d : (P).size (coset i j) = 2 := by
    apply Complex.ofReal_injective
    rw [(P).projection_integral (coset_projection n j),coset,map_add,← (P).measure_integral,
      ← (P).measure_integral,FusionBialgebra.measure,FusionBialgebra.measure,
      w.bialgebra_weight,w.bialgebra_weight,a,b]
    norm_num
  have r := coset_minimizer n e j
  rw [Minimizer,coset_size n] at r
  rw [Minimizer,d,coset_image_of_weights w a b]
  exact r

theorem inverseRange_at (e : i*i = 1) {j : G}
    (a : w.value j = 1) (b : w.value (i*j) = 1) :
    (P).inverseRange (coset i j) i ≠ 0 := by
  have r : (P).fourierRange (coset i j) = average i := by
    rw [fourierRange,coset_image_of_weights w a b]
    exact coset_range e j
  rw [inverseRange,r]
  change w.fourier.symm _ _ ≠ 0
  rw [w.inverse_eq,average,map_smul,map_add,show (1 : Carrier G) = B 1 from
    (fusion G).basis_unit.symm]
  change (1/2 : ℂ) • ((B).repr (B 1) i + (B).repr (B i) i) / _ ≠ 0
  rw [Module.Basis.repr_self_apply,Module.Basis.repr_self_apply,ite_eq_left rfl]
  apply div_ne_zero _ (w.ne _)
  split <;> norm_num

theorem coset_bishift_iff (u : ∀ k, 1 ≤ w.value k) (n : i ≠ 1) (e : i*i = 1) {j : G}
    (a : w.value j = 1) (b : w.value (i*j) = 1) :
    (∃ d, (P).Bishift d (coset i j)) ↔ w.value i = 1 := by
  rw [(coset_minimal w n e a b).bishift_criterion ((bound_iff_weights w).mpr u)]
  refine ⟨fun h => (intrinsic_iff w i).mp (h (inverseRange_at w e a b)),?_⟩
  intro h l hl
  by_cases t : l = 1
  · subst l
    exact (P).standardAtoms_unit
  by_cases k : l = i
  · subst l
    exact (intrinsic_iff w _).mpr h
  exfalso
  apply hl
  have r : (P).fourierRange (coset i j) = average i := by
    rw [fourierRange,coset_image_of_weights w a b]
    exact coset_range e j
  rw [inverseRange,r]
  change w.fourier.symm _ _ = 0
  rw [w.inverse_eq,average,map_smul,map_add,show (1 : Carrier G) = B 1 from
    (fusion G).basis_unit.symm]
  change (1/2 : ℂ) • ((B).repr (B 1) l + (B).repr (B i) l) / _ = 0
  simp [k,t]

theorem coset_obstruction (u : ∀ k, 1 ≤ w.value k) (n : i ≠ 1) (e : i*i = 1) {j : G}
    (a : w.value j = 1) (b : w.value (i*j) = 1) (c : w.value i ≠ 1) :
    (P).transform.Bound 1 ∧ (P).Minimizer (coset i j) ∧
      (P).transform.Extremal (coset i j) ∧ IsStarProjection (coset i j) ∧
      (¬ ∃ d, (P).RightShift d (coset i j)) ∧ ¬ ∃ d, (P).Bishift d (coset i j) := by
  have v := (bound_iff_weights w).mpr u
  have m := coset_minimal w n e a b
  have k := mt (coset_bishift_iff w u n e a b).mp c
  exact ⟨v,m,(minimizer_iff_extremal v m.nonzero).mp m,coset_projection n j,
    fun ⟨_,s⟩ => k ⟨_,s.bishift⟩,k⟩

end CatLib.FusionBialgebra.FiniteGroup
