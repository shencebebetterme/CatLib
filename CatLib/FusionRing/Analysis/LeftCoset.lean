/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:25:57 +08:00
-/
module

public import CatLib.FusionRing.Analysis.CosetScale

/-! # Conjugate subgroups and left shifts

A left shift can fail to be any right shift under the canonical
normalization of Definition 2.13. The example below satisfies the
Fourier endpoint estimate. It tests Corollary 6.14 without imposing
the multiplicativity of weights used in its proof.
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

theorem coset_subgroup (n : i ≠ 1) (e : i*i = 1) (k : w.value i = 1) :
    (P).Biprojection (coset i 1) := by
  have h : w.value (i*1) = 1 := by rwa [mul_one]
  refine ⟨coset_projection n _,(coset_minimal w n e w.unit h).nonzero,
    2,average i,average_projection e,?_⟩
  rw [coset_image_of_weights w (j := 1) w.unit h,coset_image,
    show B 1 = 1 from (fusion G).basis_unit,mul_one,average,smul_smul]
  norm_num

theorem coset_left (n : i ≠ 1) (e : i*i = 1) {j : G}
    (a : w.value j = 1) (b : w.value (i*j) = 1) (k : w.value (j⁻¹*i*j) = 1) :
    (P).LeftShift (coset (j⁻¹*i*j) 1) (coset i j) := by
  have m : j⁻¹*i*j ≠ 1 := by
    intro h
    apply n
    calc
      _ = j * (j⁻¹*i*j) * j⁻¹ := by group
      _ = 1 := by simp [h]
  have g : j⁻¹*i*j*(j⁻¹*i*j) = 1 := by
    calc
      _ = j⁻¹*(i*i)*j := by group
      _ = 1 := by simp [e]
  have l : w.value (j⁻¹*i*j*1) = 1 := by rwa [mul_one]
  have u : w.value (1:G) = 1 := w.unit
  have h : (P).size (coset (j⁻¹*i*j) 1) = 2 := by
    rw [weighted_size w m,l,u]; norm_num
  refine ⟨coset_subgroup w m g k,coset_projection n _,?_,?_⟩
  · rw [h,weighted_size w n,a,b]; norm_num
  apply (P).fourier.injective
  rw [(P).fourier_convolution,map_smul,h,coset_image_of_weights w a b,
    coset_image_of_weights w u l,coset_image,coset_image,show B 1 = 1 from
      (fusion G).basis_unit,mul_one,mul_assoc,mul_add,mul_one,product,
    show j*(j⁻¹*i*j) = i*j by group,add_mul,one_mul,mul_add,product,product,
    ← mul_assoc i,e,one_mul,Complex.ofReal_ofNat]
  rw [add_mul,one_mul,product]
  module

theorem range_mismatch (n : i ≠ 1) (e : i*i = 1) {j : G} (ne : i*j ≠ j*i) :
    (standard G).LeftShift (coset (j⁻¹*i*j) 1) (coset i j) ∧
    (standard G).fourierRange (coset i j) ≠ (standard G).dualProj (coset (j⁻¹*i*j) 1) := by
  have t := coset_left (unitWeights G) (j := j) n e rfl rfl rfl
  refine ⟨t,?_⟩
  have g : j⁻¹*i*j*(j⁻¹*i*j) = 1 := by
    calc
      _ = j⁻¹*(i*i)*j := by group
      _ = 1 := by simp [e]
  have k : (standard G).Biprojection (coset (j⁻¹*i*j) 1) := t.base
  rw [fourierRange,← k.range,coset_range e,coset_range g]
  intro a
  have z := (average_injective a).symm
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at z
  exact ne z

namespace Permutation
abbrev H := Equiv.Perm (Fin 3)

def flip : H := Equiv.swap 0 1
def step : H := Equiv.swap 1 2

def asymmetric : (fusion H).Weights where
  value k := if k = flip then 2 else 1
  pos k := by split <;> norm_num
  dual k := by
    simp only [show (fusion H).dual k = k⁻¹ from rfl,inv_eq_iff_eq_inv,
      show flip⁻¹ = flip by decide]
  unit := rfl

local notation "Q" => asymmetric.bialgebra

/-- The shift in Corollary 6.14 need not exist, even with endpoint one. -/
theorem left_only :
    (Q).transform.Bound 1 ∧ (Q).LeftShift (coset (step⁻¹*flip*step) 1) (coset flip step) ∧
      (¬ ∃ b, (Q).RightShift b (coset flip step)) := by
  have v := coset_obstruction asymmetric (i := flip) (j := step)
    (by intro k; change 1 ≤ if k = flip then (2 : ℝ) else 1; split <;> norm_num)
    (by decide) (by decide) rfl rfl (by change (2:ℝ) ≠ 1; norm_num)
  exact ⟨v.1,coset_left asymmetric (by decide) (by decide) rfl rfl rfl,v.2.2.2.2.1⟩

end Permutation

end CatLib.FusionBialgebra.FiniteGroup
