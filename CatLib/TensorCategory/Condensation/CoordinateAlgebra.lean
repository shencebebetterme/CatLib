/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:55:33 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.DirectSum
public import CatLib.TensorCategory.Condensation.QSystem

/-! # The algebra of functions on a finite set in a tensor category

For a direct sum of copies of the tensor unit, the coordinate
projections determine the algebra with pointwise multiplication.
We use a resolution to allow arbitrary choices of the direct sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory.Resolution
open CategoryTheory Category MonoidalCategory MonoidalPreadditive Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {C : Type*} [Category* C] [Preadditive C] {J : Type*} [Fintype J]
    {S : J → C} {X Y : C} (r : Resolution S X)

theorem from_ext {f g : X ⟶ Y} (h : ∀ j, r.incl j ≫ f = r.incl j ≫ g) : f = g := by
  rw [← id_comp f,← id_comp g,← r.total]
  simp only [Preadditive.sum_comp,assoc,h]

theorem to_ext {f g : Y ⟶ X} (h : ∀ j, f ≫ r.proj j = g ≫ r.proj j) : f = g := by
  rw [← comp_id f,← comp_id g,← r.total]
  simp only [Preadditive.comp_sum,← assoc,h]

def ofBiproduct (S : J → C) [HasBiproduct S] : Resolution S (⨁ S) where
  incl := biproduct.ι S
  proj := biproduct.π S
  self := biproduct.ι_π_self S
  other := biproduct.ι_π_ne S
  total := biproduct.total

variable [MonoidalCategory C] [MonoidalPreadditive C]

theorem tensor_ext {L : Type*} [Fintype L] {T : L → C} {Z : C} (s : Resolution T Y)
    {f g : X ⊗ Y ⟶ Z} (h : ∀ i j, (r.incl i ⊗ₘ s.incl j) ≫ f = (r.incl i ⊗ₘ s.incl j) ≫ g) :
    f = g := by
  have a (i : J) : r.incl i ▷ Y ≫ f = r.incl i ▷ Y ≫ g := by
    rw [← id_comp (r.incl i ▷ Y ≫ f),← id_comp (r.incl i ▷ Y ≫ g),← whiskerLeft_id,
      ← s.total,whiskerLeft_sum]
    simp only [Preadditive.sum_comp,whiskerLeft_comp,assoc]
    exact Finset.sum_congr rfl fun j _ => by rw [← tensorHom_def'_assoc,h,tensorHom_def'_assoc]
  rw [← id_comp f,← id_comp g,← id_whiskerRight,← r.total,sum_whiskerRight]
  simp only [Preadditive.sum_comp,comp_whiskerRight,assoc,a]

end CatLib.CStarCategory.Resolution

namespace CatLib.CoordinateAlgebra
open CategoryTheory Category MonoidalCategory MonoidalPreadditive CStarCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    {J : Type*} [Fintype J] {A : C} (r : Resolution (fun _ : J => 𝟙_ C) A)
local notation "u" => λ_ (𝟙_ C)

def one : 𝟙_ C ⟶ A := ∑ i, r.incl i

def mul : A ⊗ A ⟶ A := ∑ i, (r.proj i ⊗ₘ r.proj i) ≫ (u).hom ≫ r.incl i

@[reassoc]
theorem one_proj (i : J) : one r ≫ r.proj i = 𝟙 _ := by
  rw [one,Preadditive.sum_comp,Finset.sum_eq_single i]
  · exact r.self i
  · exact fun _ _ h => r.other h
  · exact fun h => (h (Finset.mem_univ _)).elim

@[reassoc]
theorem mul_proj (i : J) : mul r ≫ r.proj i = (r.proj i ⊗ₘ r.proj i) ≫ (u).hom := by
  rw [mul,Preadditive.sum_comp,Finset.sum_eq_single i]
  · simp only [assoc,r.self,comp_id]
  · intro j _ h
    simp only [assoc,r.other h,comp_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [MonoidalPreadditive C]

/-- Multiplication is computed componentwise. -/
@[instance_reducible] def algebra : MonObj A where
  one := one r
  mul := mul r
  one_mul := by
    apply r.to_ext
    intro i
    rw [assoc,mul_proj,whiskerRight_comp_tensorHom_assoc,one_proj,id_tensorHom,
      leftUnitor_naturality]
  mul_one := by
    apply r.to_ext
    intro i
    rw [assoc,mul_proj,whiskerLeft_comp_tensorHom_assoc,one_proj,tensorHom_id,
      unitors_equal,rightUnitor_naturality]
  mul_assoc := by
    apply r.to_ext
    intro i
    simp only [assoc,mul_proj,whiskerRight_comp_tensorHom_assoc,whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc,← tensorHom_comp_whiskerLeft_assoc,
      ← associator_naturality_assoc]
    congr 1
    monoidal

@[reassoc]
theorem mul_same (i : J) : (r.incl i ⊗ₘ r.incl i) ≫ mul r = (u).hom ≫ r.incl i := by
  apply r.to_ext
  intro j
  rw [assoc,mul_proj,tensorHom_comp_tensorHom_assoc,assoc]
  by_cases h : i = j
  · subst j
    simp only [r.self,id_tensorHom,whiskerLeft_id,id_comp,comp_id]
  · simp only [r.other h,zero_tensor,zero_comp,comp_zero]

@[reassoc]
theorem mul_other {i j : J} (h : i ≠ j) : (r.incl i ⊗ₘ r.incl j) ≫ mul r = 0 := by
  apply r.to_ext
  intro l
  rw [assoc,mul_proj,tensorHom_comp_tensorHom_assoc,zero_comp]
  by_cases e : i = l
  · subst l
    rw [r.other (Ne.symm h),tensor_zero,zero_comp]
  · rw [r.other e,zero_tensor,zero_comp]

end CatLib.CoordinateAlgebra
