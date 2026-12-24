/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:23:58 +08:00
-/
module

public import CatLib.FusionRing.Analysis.WeightedCosets

/-! # Support equality on cosets with unequal weights

The product of support sizes can equal one without a multiple of a
partial isometry at the source. Scaling the individual coefficients
keeps the Fourier image and changes the support size at the source.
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

def scaledCoset (i j : G) : G → ℂ :=
  (w.value j : ℂ)⁻¹ • point j + (w.value (i*j) : ℂ)⁻¹ • point (i*j)

theorem scaled_image (i j : G) :
    (P).fourier (scaledCoset w i j) = (standard G).fourier (coset i j) := by
  rw [scaledCoset,coset,map_add,map_add,map_smul,map_smul,(P).fourier_point,
    (P).fourier_point,w.bialgebra_weight,w.bialgebra_weight,inv_smul_smul₀ (w.ne _),
    inv_smul_smul₀ (w.ne _),w.bialgebra_atom,w.bialgebra_atom,fourier_point,fourier_point]
  rfl

omit [Fintype G] in
theorem scaled_modulus (n : i ≠ 1) (j : G) :
    modulus (scaledCoset w i j) = scaledCoset w i j := by
  have k : i*j ≠ j := by simpa
  ext1 l
  by_cases u : l = j
  · subst l
    simp [scaledCoset,modulus,point_apply,k.symm]
    exact (w.pos _).le
  by_cases v : l = i*j
  · subst l
    simp [scaledCoset,modulus,point_apply,k]
    exact (w.pos _).le
  simp [scaledCoset,modulus,point_apply,u,v]

omit [Fintype G] in
theorem scaled_support (n : i ≠ 1) (j : G) :
    supportProj (scaledCoset w i j) = coset i j := by
  have k : i*j ≠ j := by simpa
  ext1 l
  by_cases u : l = j
  · subst l
    simp [supportProj,scaledCoset,coset,indicator,point_apply,k.symm,w.ne]
  by_cases v : l = i*j
  · subst l
    simp [supportProj,scaledCoset,coset,indicator,point_apply,k,w.ne]
  simp [supportProj,scaledCoset,coset,indicator,point_apply,u,v]

theorem weighted_size (n : i ≠ 1) (j : G) :
    (P).size (coset i j) = w.value j ^ 2 + w.value (i*j) ^ 2 := by
  apply Complex.ofReal_injective
  rw [(P).projection_integral (coset_projection n j),coset,map_add,← (P).measure_integral,
    ← (P).measure_integral,FusionBialgebra.measure,FusionBialgebra.measure,
    w.bialgebra_weight,w.bialgebra_weight,Complex.ofReal_add]

theorem scaled_size (n : i ≠ 1) (j : G) :
    (P).size (scaledCoset w i j) = w.value j ^ 2 + w.value (i*j) ^ 2 := by
  rw [← weighted_size w n,(P).size_projection (coset_projection n j),size,scaled_support w n]

theorem scaled_target_size (n : i ≠ 1) (e : i*i = 1) (j : G) :
    (P).trace_positive.size ((P).fourier (scaledCoset w i j)) = 1/2 := by
  have h := coset_minimizer n e j
  rw [Minimizer,coset_size n] at h
  rw [scaled_image]
  change (standard G).trace_positive.size ((standard G).fourier _) = _
  linarith

theorem scaled_partial (n : i ≠ 1) {j : G}
    (h : MultipleOfPartial (scaledCoset w i j)) : w.value j = w.value (i*j) := by
  have a := ((P).integral_positive.support_partial_iff _).mpr h
  rw [(P).function_norm (by simp),(P).function_norm (by simp),(P).lpNorm_infty,
    (P).function_size] at a
  have z := (P).flat_of_one a
  rw [scaled_modulus w n,scaled_support w n] at z
  have k : i*j ≠ j := by simpa
  have s := congrFun z j
  have t := congrFun z (i*j)
  simp only [coset,scaledCoset,Pi.smul_apply,Pi.add_apply,point_self,point_apply,
    ite_eq_right k,ite_eq_right k.symm,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero] at s t
  exact Complex.ofReal_injective (inv_injective (s.trans t.symm))

/-- Counterexamples to the implication (2) → (3) in Theorem 6.12. -/
theorem scaled_extremal_fails (n : i ≠ 1) (e : i*i = 1) {j : G}
    (a : w.value j ^ 2 + w.value (i*j) ^ 2 = 2) (b : w.value j ≠ w.value (i*j)) :
    (P).Minimizer (scaledCoset w i j) ∧ ¬ MultipleOfPartial (scaledCoset w i j) := by
  refine ⟨?_,mt (scaled_partial w n) b⟩
  rw [Minimizer,scaled_size w n,scaled_target_size w n e,a]
  norm_num

/-- Equal weights with squared sum one give a shift of the unit.
Here the support product is one half, violating 6.7(4) and 6.9. -/
theorem small_shift (n : i ≠ 1) (e : i*i = 1) {j : G}
    (a : w.value j ^ 2 + w.value (i*j) ^ 2 = 1) (b : w.value j = w.value (i*j)) :
    (P).RightShift (point 1) (coset i j) ∧ (P).Bishift (point 1) (coset i j) ∧
      (P).size (coset i j) * (P).trace_positive.size ((P).fourier (coset i j)) = 1/2 ∧
      (P).fourierRange (coset i j) ≠ (P).dualProj (point 1) := by
  have v : (P).Biprojection (point (P).unit) := by
    refine ⟨point_projection _,point_ne_zero _,1,1,⟨mul_one _,star_one _⟩,?_⟩
    rw [(P).point_unit,LinearEquiv.apply_symm_apply,one_smul]
  have t : (P).size (point (P).unit) = 1 := by
    rw [(P).size_point,FusionBialgebra.measure,(P).weight_unit,one_pow]
  have r : (P).RightShift (point (P).unit) (coset i j) := by
    refine ⟨v,coset_projection n j,?_,?_⟩
    · rw [t,weighted_size w n,a]
    rw [t,Complex.ofReal_one,one_smul,(P).unit_convolution]
  have d := scaled_target_size w n e j
  rw [scaledCoset,← b,← smul_add,map_smul,
    (P).trace_positive.size_smul (inv_ne_zero (w.ne _))] at d
  refine ⟨r,r.bishift,?_,?_⟩
  · rw [weighted_size w n,a,one_mul]
    exact d
  intro h
  change (P).trace_positive.size ((P).fourier (coset i j)) = _ at d
  rw [fourierRange] at h
  rw [IsPositiveTrace.size,h] at d
  have z := v.dual_mass
  rw [t,one_mul] at z
  exact (by norm_num : (1:ℝ) ≠ 1/2) (z.symm.trans d)

end CatLib.FusionBialgebra.FiniteGroup
