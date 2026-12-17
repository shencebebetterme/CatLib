/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:00:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedGerms

/-! # The absolute value on the bounded ultrapower modulo infinitesimals

A bounded family whose limit size is positive admits a bounded inverse.
This identifies the maximal ideal and lets the real ultralimit of the
absolute values descend to a non-Archimedean absolute value on the
residue field. Constants retain their original sizes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open Filter ValuedDescent IsLocalRing
open scoped Classical NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {ι K : Type*} [Field K] (U : Ultrafilter ι) (w : AbsoluteValue K ℝ≥0)

theorem size_one : size U w 1 = 1 := by simpa using size_const U w 1

theorem size_zero : size U w 0 = 0 := by simpa using size_const U w 0

theorem size_unit (x : B U w) : IsUnit x ↔ size U w x ≠ 0 := by
  constructor
  · intro hx he
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have h := size_mul U w x y
    rw [hy, size_one, he, zero_mul] at h
    exact one_ne_zero h
  · intro hn
    obtain ⟨f, hf⟩ := surj U x.val
    obtain ⟨r, hr, hs⟩ := exists_between (lt_of_le_of_ne zero_le hn.symm)
    have he : ∀ᶠ i in U, r < w (f i) :=
      (tendsto_size U w x hf).eventually (lt_mem_nhds hs)
    have hne : x.val ≠ 0 := by
      intro hx
      have h : x = 0 := Subtype.ext hx
      exact hn (h.symm ▸ size_zero U w)
    have hin : x.val⁻¹ ∈ boundedRing U w := by
      refine ⟨fun i => (f i)⁻¹, by rw [← hf]; rfl, r⁻¹, he.mono fun i hi => ?_⟩
      rw [map_inv₀]
      exact inv_anti₀ hr hi.le
    exact IsUnit.of_mul_eq_one (⟨_, hin⟩ : B U w) (Subtype.ext (mul_inv_cancel₀ hne))

theorem size_eq_zero (x : B U w) : size U w x = 0 ↔ residue (B U w) x = 0 := by
  exact not_iff_not.mp (((residue_ne_zero_iff_isUnit x).trans (size_unit U w x)).symm)

theorem size_max (hw : IsNonarchimedean w) (x y : B U w) :
    size U w (x+y) ≤ max (size U w x) (size U w y) := by
  obtain ⟨f,hf⟩ := surj U x.val
  obtain ⟨g,hg⟩ := surj U y.val
  have he : quotient U (f+g) = (x+y).val := by rw [map_add, hf, hg]; rfl
  exact le_of_tendsto_of_tendsto (tendsto_size U w _ he)
    ((tendsto_size U w _ hf).max (tendsto_size U w _ hg)) (Eventually.of_forall fun i => hw _ _)

theorem size_eq (hw : IsNonarchimedean w) {x y : B U w}
    (he : residue (B U w) x = residue (B U w) y) : size U w x = size U w y := by
  have le {a b : B U w} (h : residue (B U w) a = residue (B U w) b) :
      size U w a ≤ size U w b := by
    have h0 := (size_eq_zero U w (a-b)).mpr (by rw [map_sub, h, sub_self])
    simpa only [sub_add_cancel, h0, max_eq_right zero_le] using size_max U w hw (a-b) b
  exact le_antisymm (le he) (le he.symm)

def norm (z : FieldLimit U w) := size U w (residue_surjective z).choose

variable {w} (hw : IsNonarchimedean w)
include hw

theorem norm_residue (x : B U w) : norm U w (residue (B U w) x) = size U w x :=
  size_eq U w hw (residue_surjective _).choose_spec

theorem norm_max (x y : FieldLimit U w) : norm U w (x+y) ≤ max (norm U w x) (norm U w y) := by
  obtain ⟨a, rfl⟩ := residue_surjective x
  obtain ⟨b, rfl⟩ := residue_surjective y
  rw [← map_add, norm_residue U hw, norm_residue U hw, norm_residue U hw]
  exact size_max U w hw a b

def absolute (hw : IsNonarchimedean w) : AbsoluteValue (FieldLimit U w) ℝ≥0 where
  toFun := norm U w
  map_mul' := by
    intro x y
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    rw [← map_mul, norm_residue U hw, norm_residue U hw, norm_residue U hw, size_mul]
  nonneg' := fun _ => zero_le
  eq_zero' := by
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [norm_residue U hw, size_eq_zero]
  add_le' := fun x y => (norm_max U hw x y).trans
    (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))

theorem nonarchimedean : IsNonarchimedean (absolute U hw) := norm_max U hw

theorem abs_residue (x : B U w) :
    absolute U hw (residue (B U w) x) = size U w x := norm_residue U hw x

theorem abs_incl (a : K) : absolute U hw (incl U w a) = w a :=
  (abs_residue U hw _).trans (size_const U w a)

theorem tendsto_residue (x : B U w) {f : ι → K} (hf : quotient U f = x.val) :
    Tendsto (w ∘ f) U (𝓝 (absolute U hw (residue (B U w) x))) := by
  rw [abs_residue]
  exact tendsto_size U w _ hf

end CatLib.Frobenius.UltraLimit
