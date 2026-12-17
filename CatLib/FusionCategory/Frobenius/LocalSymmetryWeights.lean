/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:36:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalChainComparison
public import CatLib.FusionCategory.Frobenius.LocalProjection
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.Subcategory

/-! # Conjugation and weighted sums on the two local subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalChain
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The two multiplicity matrices for conjugation by X and X* are transposes. -/
theorem conjugate_reciprocity (X : C) (i j : SimpleClass C) :
    Module.finrank ℂ (i.rep ⟶ X ⊗ j.rep ⊗ Xᘁ) =
    Module.finrank ℂ (j.rep ⟶ (Xᘁ : C) ⊗ i.rep ⊗ (Xᘁ : C)ᘁ) := by
  obtain ⟨δ⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X
  let a := (tensorLeftHomLinearEquiv ℂ i.rep X (Xᘁ : C) (j.rep ⊗ Xᘁ)).symm
  let b := (tensorRightHomLinearEquiv ℂ ((Xᘁ : C) ⊗ i.rep) X (Xᘁ : C) j.rep).symm
  let c := α_ (Xᘁ : C) i.rep X ≪≫ whiskerLeftIso (Xᘁ : C) (whiskerLeftIso i.rep δ)
  exact (a.trans b).finrank_eq.trans ((simple_hom_finrank_swap ℂ j.rep _).symm.trans
    (Linear.homCongr ℂ (Iso.refl _) c).finrank_eq)

/-- Simples of the local subcategory, with the ambient tensor structure. -/
def localClasses (X : C) := Local.generated (X ⊗ Xᘁ)

theorem localClasses_mem (X : C) (i : SimpleClass C) :
    (localClasses X).mem i ↔ localSubcategory X i.rep := by
  rw [← ClosedSimpleClasses.simple_rep,localClasses,Local.generated_property]
  rfl

/-- A simple supported on one side is transported to the opposite side by
conjugation. This also holds for preimages in the spherical cover. -/
theorem conjugate_support {B : Type*} [Category* B] [FusionCategory ℂ B] (F : B ⥤ C)
    (X : C) [Simple X] (T : B)
    (e : ∀ A, F.obj (T ⊗ A ⊗ Tᘁ) ≅ X ⊗ F.obj A ⊗ Xᘁ)
    (j : SimpleClass B) (hj : localSubcategory (Xᘁ : C) (F.obj j.rep))
    (i : SimpleClass B) (hi : Module.finrank ℂ (i.rep ⟶ T ⊗ j.rep ⊗ Tᘁ) ≠ 0) :
    localSubcategory X (F.obj i.rep) := by
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hi)
  let := mono_of_nonzero_from_simple hf
  let r := retractMono f
  have h := (local_tensor X).of_iso (e j.rep).symm (opposite_step X _ hj)
  exact of_retract (local_tensor X)
    ⟨F.map r.i,F.map r.r,by rw [← F.map_comp,r.retract,F.map_id]⟩ h

variable [Fintype (SimpleClass C)] {K : Type*} [Field K]

/-- Sum one column of the matrix, using only the supported labels. -/
private theorem column_weight (X : C) (d : C → K)
    (expand : ∀ A : C, d A = ∑ i : SimpleClass C, (Module.finrank ℂ (i.rep ⟶ A) : K) * d i.rep)
    (tensor : ∀ A B : C, d (A ⊗ B) = d A * d B)
    (P : SimpleClass C → Prop) (j : SimpleClass C)
    (incl : ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ X ⊗ j.rep ⊗ Xᘁ) ≠ 0 → P i) :
    ∑ i ∈ Finset.univ.filter P,
      (Module.finrank ℂ (i.rep ⟶ X ⊗ j.rep ⊗ Xᘁ) : K) * d i.rep * d j.rep =
      d X * d (Xᘁ : C) * d j.rep ^ 2 := by
  rw [← Finset.sum_mul,Finset.sum_subset (Finset.filter_subset _ _),← expand,tensor,tensor]
  · ring
  · intro i hi hn
    have z : Module.finrank ℂ (i.rep ⟶ X ⊗ j.rep ⊗ Xᘁ) = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hi,incl i h⟩)
    rw [z,Nat.cast_zero,zero_mul]

/-- The double sum of conjugation multiplicities with a dimension weight
on each index can be evaluated in either order. No positivity is required. -/
theorem conjugate_weight_symmetry (X : C) (d : C → K)
    (expand : ∀ A : C, d A = ∑ i : SimpleClass C, (Module.finrank ℂ (i.rep ⟶ A) : K) * d i.rep)
    (tensor : ∀ A B : C, d (A ⊗ B) = d A * d B)
    (double : d ((Xᘁ : C)ᘁ : C) = d X)
    (nz : d X * d (Xᘁ : C) ≠ 0)
    (P Q : SimpleClass C → Prop)
    (incl : ∀ j, Q j → ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ X ⊗ j.rep ⊗ Xᘁ) ≠ 0 → P i)
    (rev : ∀ i, P i → ∀ j : SimpleClass C,
      Module.finrank ℂ (j.rep ⟶ (Xᘁ : C) ⊗ i.rep ⊗ (Xᘁ : C)ᘁ) ≠ 0 → Q j) :
    ∑ i ∈ Finset.univ.filter P, d i.rep ^ 2 = ∑ j ∈ Finset.univ.filter Q, d j.rep ^ 2 := by
  apply mul_left_cancel₀ nz
  conv_lhs => rw [mul_comm (d X),← double]
  rw [Finset.mul_sum,Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.univ.filter P, ∑ j ∈ Finset.univ.filter Q,
      (Module.finrank ℂ (j.rep ⟶ (Xᘁ : C) ⊗ i.rep ⊗ (Xᘁ : C)ᘁ) : K) * d j.rep * d i.rep :=
      Finset.sum_congr rfl fun i hi =>
        (column_weight (Xᘁ : C) d expand tensor Q i (rev i (Finset.mem_filter.mp hi).2)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← column_weight X d expand tensor P j (incl j (Finset.mem_filter.mp hj).2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [conjugate_reciprocity X i j]
      ring

/-- Apply the double sum to the preimages of the two local subcategories.
The isomorphisms below are identities for the identity and the cover forgetful functors. -/
theorem local_weight_symmetry {B : Type*} [Category* B] [FusionCategory ℂ B] (F : C ⥤ B)
    (X : B) [Simple X] (T : C)
    (e : ∀ A, F.obj (T ⊗ A ⊗ Tᘁ) ≅ X ⊗ F.obj A ⊗ Xᘁ)
    (e' : ∀ A, F.obj ((Tᘁ : C) ⊗ A ⊗ (Tᘁ : C)ᘁ) ≅ (Xᘁ : B) ⊗ F.obj A ⊗ (Xᘁ : B)ᘁ)
    (d : C → K)
    (expand : ∀ A : C, d A = ∑ i : SimpleClass C, (Module.finrank ℂ (i.rep ⟶ A) : K) * d i.rep)
    (tensor : ∀ A B : C, d (A ⊗ B) = d A * d B)
    (iso : ∀ {A B : C}, (A ≅ B) → d A = d B)
    (nz : d T * d (Tᘁ : C) ≠ 0) :
    ∑ i ∈ Finset.univ.filter (fun i : SimpleClass C => localSubcategory X (F.obj i.rep)),
      d i.rep ^ 2 =
    ∑ i ∈ Finset.univ.filter (fun i : SimpleClass C => localSubcategory (Xᘁ : B) (F.obj i.rep)),
      d i.rep ^ 2 := by
  obtain ⟨δ⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) T
  refine conjugate_weight_symmetry T d expand tensor (iso δ.symm) nz _ _
    (conjugate_support F X T e) ?_
  let := simple_rightDual ℂ X
  obtain ⟨δ'⟩ := semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X
  intro i hi
  apply conjugate_support F (Xᘁ : B) (Tᘁ : C) e' i
  rw [← local_congr δ']
  exact hi

/-- §11. The two local subcategories have equal Frobenius–Perron dimension. -/
theorem local_fpDim_symmetry (X : C) [Simple X] :
    (localClasses X).fpDim = (localClasses (Xᘁ : C)).fpDim := by
  let := simple_rightDual ℂ X
  have h (Y : C) : (localClasses Y).mem = fun i => localSubcategory Y i.rep :=
    funext fun i => propext (localClasses_mem Y i)
  rw [ClosedSimpleClasses.fpDim_eq_sum,ClosedSimpleClasses.fpDim_eq_sum,h,h]
  exact local_weight_symmetry (𝟭 C) X X (fun _ => Iso.refl _) (fun _ => Iso.refl _)
    (fusionFPDim ℂ) (fusionFPDim_sum_simples ℂ) (fusionFPDim_tensor ℂ) (fusionFPDim_iso ℂ)
    (mul_ne_zero (fusionFPDim_pos_of_nonzero ℂ X (Simple.not_isZero X)).ne'
      (fusionFPDim_pos_of_nonzero ℂ (Xᘁ : C) (Simple.not_isZero _)).ne')

end CatLib.Frobenius.LocalChain
