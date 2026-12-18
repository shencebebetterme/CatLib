/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:00:11 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Dimension
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # The induced algebra as the regular object of a fusion kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorFunctor
section
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
    {R : D ⥤ C} (a : F ⊣ R)

include a

theorem kernel_dimension (h : IsNormalTensorFunctor F) :
    letI := (kernel k F).isMonoidal
    letI := (kernel k F).finiteTensorCategory k
    globalFPDim k (tensorKernel F).FullSubcategory = fpDim k (R.obj (𝟙_ D)) := by
  let := (kernel k F).isMonoidal
  let := (kernel k F).finiteTensorCategory k
  let := (kernel k F).isTensorFunctor_inclusion k
  let i := (tensorKernel F).ι
  let := colimits k (F := i)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let b := Adjunction.ofIsLeftAdjoint i
  have t : tensorKernel F (R.obj (𝟙_ D)) :=
    (IsNormalTensorFunctor.iff_right k (leftFromRight a).2 a).mp h
  have := (counit_iso_iff k b (R.obj (𝟙_ D))).mpr ⟨⟨_,t⟩,⟨Iso.refl _⟩⟩
  exact (kernel_weight k b a (fun X => X.property)).symm.trans
    (fpDim_iso k (asIso (b.counit.app (R.obj (𝟙_ D)))))

open scoped Classical in
theorem kernel_multiplicity (h : IsNormalTensorFunctor F) (X : C) [Simple X] :
    (Module.finrank k (X ⟶ R.obj (𝟙_ D)) : ℝ) =
      if tensorKernel F X then fpDim k X else 0 := by
  split_ifs with t
  · exact multiplicity k a t
  · have z (f : X ⟶ R.obj (𝟙_ D)) : f = 0 := by
      by_contra ne
      let := mono_of_nonzero_from_simple ne
      exact t ((kernel k F).subquotient ⟨X,f,𝟙 X,inferInstance,inferInstance⟩
        ((IsNormalTensorFunctor.iff_right k (leftFromRight a).2 a).mp h))
    let : Subsingleton (X ⟶ R.obj (𝟙_ D)) := ⟨fun f g => (z f).trans (z g).symm⟩
    simp [Module.finrank_zero_of_subsingleton]

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
    {R : D ⥤ C} (a : F ⊣ R)

include a in
theorem simple_retract {X : C} [Simple X] (h : tensorKernel F X) :
    Nonempty (Retract X (R.obj (𝟙_ D))) := by
  have pos := fpDim_of_nonzero k (Simple.not_isZero X)
  rw [← multiplicity k a h] at pos
  have p : 0 < Module.finrank k (X ⟶ R.obj (𝟙_ D)) := by exact_mod_cast pos
  let := (Module.finrank_pos_iff (R := k)).mp p
  obtain ⟨f,n⟩ := exists_ne (0 : X ⟶ R.obj (𝟙_ D))
  obtain ⟨g,w⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract n
  exact ⟨⟨f,g,w⟩⟩

open scoped Classical in
include a in
theorem regular_kernel (h : IsNormalTensorFunctor F) :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    ∃ m : SimpleClass C → ℕ, Nonempty (R.obj (𝟙_ D) ≅ SimpleClass.biproduct m) ∧
      ∀ j, (m j : ℝ) = if tensorKernel F j.rep then fpDim k j.rep else 0 := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  refine ⟨fun j => Module.finrank k (j.rep ⟶ R.obj (𝟙_ D)),⟨?_⟩,fun j => kernel_multiplicity k a h j.rep⟩
  apply IsFiniteSemisimple.isoSimpleBiproduct k (IsMultifusionCategory.semisimple (k := k) _)
  intro j
  rw [finrank_endomorphism_simple_eq_one k, mul_one]

end TensorFunctor
end CatLib
