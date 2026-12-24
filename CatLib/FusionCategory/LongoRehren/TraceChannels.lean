/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:54:43 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Rotation

/-! # Trace-orthonormal maps into simple objects

The sum in the display before Proposition 7.4 of Liu–Palcoux–Wu
uses maps to a simple, orthonormal for the categorical trace.
Here the adjoints of the isometric vertices must be divided by the
square root of that simple's dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {S X : C} [Simple S]

def projection (S X : C) [Simple S] (a : mult S X) : X ⟶ S :=
  (rootDim S)⁻¹ • dagger (vertex S X a)

theorem projection_expand (f : X ⟶ S) :
    ∑ a, (star (coeff (vertex S X a) (dagger f)) * rootDim S) • projection S X a = f := by
  have h := congrArg (daggerMap S X) (vertex_expand (dagger f))
  rw [map_sum] at h
  refine Eq.trans ?_ (h.trans (DaggerCategory.dagger_dagger f))
  refine sum_congr rfl fun a _ => ?_
  change _ = dagger (coeff _ _ • vertex S X a)
  rw [dagger_smul,projection,mul_smul,smul_inv_smul₀ (root_ne S)]

theorem projection_orthogonal (p : PivotalStructure C)
    (s : pivotalDimension ℂ p S = (fusionFPDim ℂ S : ℂ)) (a b : mult S X) :
    pivotalEndTrace p (dagger (projection S X a) ≫ projection S X b) =
      if a = b then 𝟙 (𝟙_ C) else 0 := by
  have r : star (rootDim S) = rootDim S := by simp [rootDim]
  rw [projection,projection,dagger_smul,star_inv₀,r,DaggerCategory.dagger_dagger,
    Linear.smul_comp,Linear.comp_smul,vertex_pair,smul_smul,← mul_inv,root_square]
  split
  · rw [scalar_trace,s,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (fp_positive _).ne'),one_smul]
  rw [smul_zero,← zero_smul ℂ (𝟙 S),scalar_trace,zero_mul,zero_smul]

theorem multiplication_onb (S X Y : C) [Simple S] :
    dagger (split S X Y) =
      (rootDim X * rootDim Y * rootDim S) • ∑ a, paired (projection S (X ⊗ Y) a) := by
  have r : star (rootDim S) = rootDim S := by simp [rootDim]
  rw [split_dagger,kernel_dagger]
  simp only [projection,paired_smul,star_inv₀,r,← smul_sum,smul_smul]
  congr 1
  rw [weight]
  have n := root_ne S
  field_simp

end CatLib.LongoRehren
