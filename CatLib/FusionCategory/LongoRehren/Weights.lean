/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:30:03 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Assembly

/-! # Dimension weights for the diagonal algebra

Weight a binary channel by the square root of the product of its
output dimensions divided by its input dimension. The intermediate
dimension cancels in a composite of two channels.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory MonoidalLinear Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

def rootDim (X : C) : ℂ := ↑(Real.sqrt (fusionFPDim ℂ X))

theorem fp_positive (S : C) [Simple S] : 0 < fusionFPDim ℂ S := by
  rw [← fusionFPDim_iso ℂ (SimpleClass.repOfIso S)]
  exact fusionFPDim_rep_pos ℂ _

theorem root_square (S : C) [Simple S] : rootDim S * rootDim S = (fusionFPDim ℂ S : ℂ) := by
  rw [rootDim,← Complex.ofReal_mul,Real.mul_self_sqrt (fp_positive S).le]

theorem root_ne (S : C) [Simple S] : rootDim S ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (fp_positive S)).ne'

theorem root_unit : rootDim (𝟙_ C) = 1 := by
  simp only [rootDim,fusionFPDim_unit,Real.sqrt_one,Complex.ofReal_one]

theorem root_iso {X Y : C} (e : X ≅ Y) : rootDim X = rootDim Y := by
  rw [rootDim,rootDim,fusionFPDim_iso ℂ e]

def weight (S X Y : C) := rootDim X * rootDim Y / rootDim S

theorem weight_star (S X Y : C) : star (weight S X Y) = weight S X Y := by
  simp [weight,rootDim]

theorem weight_square (S X Y : C) [Simple S] [Simple X] [Simple Y] :
    weight S X Y * weight S X Y =
      (fusionFPDim ℂ X : ℂ) * fusionFPDim ℂ Y / fusionFPDim ℂ S := by
  rw [weight,div_mul_div_comm,mul_mul_mul_comm,root_square,root_square,root_square]

def split (S X Y : C) [Simple S] : line S ⟶ line X ⊗ line Y :=
  weight S X Y • kernel S (X ⊗ Y)

theorem split_dagger (S X Y : C) [Simple S] :
    dagger (split S X Y) = weight S X Y • dagger (kernel S (X ⊗ Y)) := by
  rw [split,DaggerLinear.smul,weight_star]

variable {I : Type*} [Fintype I] (R : I ≃ SimpleClass C) (S X Y Z : C) [Simple S]

theorem weight_left (T : C) [Simple T] :
    weight T X Y * weight S T Z = rootDim X * rootDim Y * rootDim Z / rootDim S := by
  have t := root_ne T
  have s := root_ne S
  unfold weight
  field_simp

theorem weight_right (T : C) [Simple T] :
    weight T Y Z * weight S X T = rootDim X * rootDim Y * rootDim Z / rootDim S := by
  have t := root_ne T
  have s := root_ne S
  unfold weight
  field_simp

theorem split_assoc :
    (∑ i, split S (R i).rep Z ≫ split (R i).rep X Y ▷ line Z) ≫
        (α_ (line X) (line Y) (line Z)).hom =
      ∑ i, split S X (R i).rep ≫ line X ◁ split (R i).rep Y Z := by
  simp only [split,smul_whiskerRight,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,
    smul_smul,weight_left,weight_right,← smul_sum]
  exact congrArg ((rootDim X * rootDim Y * rootDim Z / rootDim S) • ·) (kernel_assoc R S X Y Z)

theorem counit_weight (S : C) [Simple S] :
    rootDim S • kernel S (𝟙_ C) = kernel S (𝟙_ C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  by_cases p : Nonempty (S ≅ 𝟙_ C)
  · rw [root_iso p.some,root_unit,one_smul]
  rw [kernel_of_disjoint p,smul_zero]

theorem kernel_dim [Simple X] :
    (rootDim X / rootDim S) • kernel S X = kernel S X := by
  by_cases p : Nonempty (S ≅ X)
  · rw [root_iso p.some,div_self (root_ne X),one_smul]
  rw [kernel_of_disjoint p,smul_zero]

theorem counit_left [Simple Y] :
    (∑ i, split S (R i).rep Y ≫ kernel (R i).rep (𝟙_ C) ▷ line Y) ≫
      (λ_ (line Y)).hom = kernel S Y := by
  have t (T : C) [Simple T] : split S T Y ≫ kernel T (𝟙_ C) ▷ line Y =
      (rootDim Y / rootDim S) • (kernel S (T ⊗ Y) ≫ kernel T (𝟙_ C) ▷ line Y) := by
    rw [split,weight,mul_comm,mul_div_right_comm,mul_smul,Linear.smul_comp,
      Linear.smul_comp,← Linear.comp_smul,← smul_whiskerRight,counit_weight]
  simp only [t,← smul_sum]
  rw [kernel_tensor_left,Linear.smul_comp,paired_unit_left,
    kernel_transport _ _ (leftUnitor_unitary _),kernel_dim]

theorem counit_right [Simple X] :
    (∑ i, split S X (R i).rep ≫ line X ◁ kernel (R i).rep (𝟙_ C)) ≫
      (ρ_ (line X)).hom = kernel S X := by
  have t (T : C) [Simple T] : split S X T ≫ line X ◁ kernel T (𝟙_ C) =
      (rootDim X / rootDim S) • (kernel S (X ⊗ T) ≫ line X ◁ kernel T (𝟙_ C)) := by
    rw [split,weight,mul_div_right_comm,mul_smul,Linear.smul_comp,
      Linear.smul_comp,← Linear.comp_smul,← whiskerLeft_smul,counit_weight]
  simp only [t,← smul_sum]
  rw [kernel_tensor_right,Linear.smul_comp,paired_unit_right,
    kernel_transport _ _ (rightUnitor_unitary _),kernel_dim]

end CatLib.LongoRehren
