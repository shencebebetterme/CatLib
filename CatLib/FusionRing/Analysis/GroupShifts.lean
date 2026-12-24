/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:53:16 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FiniteGroup
public import CatLib.FusionRing.Analysis.YoungBishift

/-! # Shifts of two-element subgroups

A right coset gives a support minimizer. Its Fourier range depends
only on the subgroup. Its initial projection instead corresponds
to the conjugated subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.FiniteGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local irreducible] IsPositiveTrace.rangeProj
variable {G : Type*} [Group G] [Fintype G]
local notation "B" => basis G
local notation "P" => standard G

theorem measure (i : G) : (P).measure i = 1 := by
  have k : (P).weight i = 1 := (unitWeights G).bialgebra_weight i
  rw [FusionBialgebra.measure,k,one_pow]

theorem fourier_point (i : G) : (P).fourier (point i) = B i := by
  have k : (P).weight i = 1 := (unitWeights G).bialgebra_weight i
  rw [(P).fourier_point,k,Complex.ofReal_one,one_smul]
  exact (unitWeights G).bialgebra_atom i

omit [Fintype G] in
def coset (i j : G) : G → ℂ := point j + point (i*j)

omit [Fintype G] in
theorem coset_projection {i : G} (n : i ≠ 1) (j : G) : IsStarProjection (coset i j) := by
  have a : i*j ≠ j := by simpa
  refine ⟨show coset i j * coset i j = coset i j from ?_,?_⟩
  · rw [coset,add_mul,mul_add,mul_add,point_mul,point_mul,point_mul,point_mul,point_self,
      point_self,point_apply,ite_eq_right a,point_apply,ite_eq_right a.symm,
      one_smul,one_smul,zero_smul,zero_smul,zero_add,add_zero]
  · rw [IsSelfAdjoint,coset,star_add,point_star,point_star]

theorem coset_size {i : G} (n : i ≠ 1) (j : G) : (P).size (coset i j) = 2 := by
  apply Complex.ofReal_injective
  rw [(P).projection_integral (coset_projection n j),coset,map_add,← (P).measure_integral,
    ← (P).measure_integral,measure,measure]
  norm_num

omit [Fintype G] in
def average (i : G) := (1/2:ℂ) • (1+B i)

omit [Fintype G] in
theorem average_projection {i : G} (e : i*i = 1) : IsStarProjection (average i) := by
  have t : i⁻¹ = i := (inv_eq_of_mul_eq_one_right e)
  have b : B 1 = 1 := (fusion G).basis_unit
  refine ⟨show average i * average i = average i from ?_,?_⟩
  · rw [average,smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,product,e,b]
    module
  · rw [IsSelfAdjoint,average,star_smul,star_add,star_one,inverse,t]
    simp

theorem coset_image (i j : G) : (P).fourier (coset i j) = (1+B i)*B j := by
  rw [coset,map_add,fourier_point,fourier_point,add_mul,one_mul,product]

theorem coset_range {i : G} (e : i*i = 1) (j : G) : (P).trace_positive.rangeProj ((P).fourier (coset i j)) = average i := by
  have b : B 1 = 1 := (fusion G).basis_unit
  have k := average_projection e
  rw [coset_image]
  apply (P).trace_positive.range_unique k
  intro v
  have r : (1+B i)*B j * B j⁻¹ = 1+B i := by rw [mul_assoc,product,mul_inv_cancel,b,mul_one]
  rw [average,mul_smul_comm,(smul_right_injective _ (by norm_num : (1/2:ℂ) ≠ 0)).eq_iff]
  constructor
  · intro h
    have t := congrArg (· * B j⁻¹) h
    rwa [mul_assoc v,r] at t
  intro h
  rw [← mul_assoc,h]

theorem coset_initial {i : G} (e : i*i = 1) (j : G) :
    (P).trace_positive.rangeProj (star ((P).fourier (coset i j))) = average (j⁻¹*i*j) := by
  have h : (j⁻¹*i*j)*(j⁻¹*i*j) = 1 := by
    calc
      _ = j⁻¹*(i*i)*j := by group
      _ = 1 := by simp [e]
  rw [← coset_range h j⁻¹,coset_image,coset_image,star_mul,star_add,star_one,inverse,inverse,
    inv_eq_of_mul_eq_one_right e,mul_add,add_mul,mul_one,one_mul,product,product,
    mul_inv_cancel_right]

theorem coset_minimizer {i : G} (n : i ≠ 1) (e : i*i = 1) (j : G) :
    (P).Minimizer (coset i j) := by
  have a : (P).trace (B i) = 0 := by
    rw [← fourier_point,(P).trace_fourier,point_apply,ite_eq_right]
    exact n.symm
  rw [Minimizer,coset_size n,IsPositiveTrace.size,coset_range e,average,map_smul,
    map_add,(P).trace_one,a]
  norm_num

theorem coset_differences {i : G} (n : i ≠ 1) (j k : G) :
    (P).differences (coset i j) = (P).differences (coset i k) := by
  have b : B 1 = 1 := (fusion G).basis_unit
  have h (v : G) : (P).fourier ((P).differences (coset i v)) =
      (1+B i) * star (1+B i) := by
    rw [differences,supportProj_eq (coset_projection n v),(P).fourier_convolution,
      (P).fourier_adjoint,coset_image,star_mul,inverse,← mul_assoc, mul_assoc _ (B v),
      product,mul_inv_cancel,b,mul_one]
  exact (P).fourier.injective ((h j).trans (h k).symm)

omit [Fintype G] in
theorem average_injective : Function.Injective (average (G := G)) := by
  intro i j e
  exact (B).injective (add_left_cancel
    (smul_right_injective _ (by norm_num : (1/2:ℂ) ≠ 0) e))

theorem range_condition_fails {i j : G} (e : i*i = 1) (ne : i*j ≠ j*i) :
    (P).DualYoung ∧ (P).weights.Multiplicative ∧
    ∃ b x y, (P).Bishift b x ∧ (P).Bishift b y ∧ (P).fourierRange x = (P).fourierRange y ∧
      ¬(P).YoungInterior x y := by
  have n : i ≠ 1 := by intro h; simp [h] at ne
  have u := coset_minimizer n e j
  have v := coset_minimizer n e 1
  have m := multiplicative G
  refine ⟨dualYoung,m,_,_,coset i 1,u.bishift m,?_,?_,?_⟩
  · rw [coset_differences n j 1]
    exact v.bishift m
  · rw [fourierRange,fourierRange,coset_range e,coset_range e]
  intro h
  have g := (h.all ((P).young_of_multiplicative m) u.nonzero v.nonzero).matched
    ((P).bound_of_multiplicative m) u.nonzero v.nonzero
  have l := g.2.2
  rw [coset_initial e,coset_range e] at l
  have k := average_injective l
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at k
  exact ne k

theorem permutation_counterexample :
    let P' := standard (Equiv.Perm (Fin 3))
    P'.DualYoung ∧ P'.weights.Multiplicative ∧
    ∃ b x y, P'.Bishift b x ∧ P'.Bishift b y ∧ P'.fourierRange x = P'.fourierRange y ∧
      ¬P'.YoungInterior x y :=
  range_condition_fails (i := Equiv.swap (0:Fin 3) 1) (j := Equiv.swap 1 2)
    (by decide) (by decide)

end CatLib.FusionBialgebra.FiniteGroup
