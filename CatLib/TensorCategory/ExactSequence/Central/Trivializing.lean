/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:57:01 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Adjoints
public import CatLib.TensorCategory.ExactSequence.Central.Triangle
public import CatLib.TensorCategory.ExactSequence.Kernel
public import CatLib.TensorCategory.Module.FiniteModules

/-! # The induced algebra detects trivial objects without dominance -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v
namespace TensorFunctor
section
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "K" => modules a
local notation "T" => rightModuleMonad (A)
local notation "J" => Monad.free (T)

/-- Full faithfulness on maps out of the image, even when R is not faithful. -/
theorem map_bijective (X : C) (Y : D) :
    Function.Bijective (fun f : F.obj X ⟶ Y => (K).map f) := by
  let E := (Iso.homCongr (freeIso a X).symm (Iso.refl ((K).obj Y))).trans
    ((T).adj.homEquiv X ((K).obj Y))
  have eq : (fun f : F.obj X ⟶ Y => E ((K).map f)) = a.homEquiv X Y := by
    funext f
    simp only [E, Equiv.trans_apply,Iso.homCongr_apply,Iso.symm_inv,Iso.refl_hom,
      comp_id,Adjunction.homEquiv_unit]
    have un : (T).adj.unit.app X = (T).η.app X := comp_id _
    rw [un,Functor.map_comp]
    change (T).η.app X ≫ (freeIso a X).hom.f ≫ R.map f = _
    rw [← assoc,freeIso_unit]
  have h : Function.Bijective (E ∘ fun f : F.obj X ⟶ Y => (K).map f) := by
    rw [show (E ∘ fun f : F.obj X ⟶ Y => (K).map f) = _ from eq]
    exact (a.homEquiv X Y).bijective
  refine ⟨fun _ _ w => h.injective (congrArg E w),fun z => ?_⟩
  obtain ⟨f,hf⟩ := h.surjective (E z)
  exact ⟨f,E.injective hf⟩

theorem free_iso_iff (X Y : C) :
    Nonempty ((J).obj X ≅ (J).obj Y) ↔ Nonempty (F.obj X ≅ F.obj Y) := by
  refine ⟨?_, fun ⟨i⟩ => ⟨freeIso a X ≪≫ (K).mapIso i ≪≫ (freeIso a Y).symm⟩⟩
  rintro ⟨j⟩
  let i := (freeIso a X).symm ≪≫ j ≪≫ freeIso a Y
  obtain ⟨f,h⟩ := (map_bijective k a X _).surjective i.hom
  obtain ⟨g,l⟩ := (map_bijective k a Y _).surjective i.inv
  dsimp only at h l
  refine ⟨⟨f,g,(map_bijective k a X _).injective ?_, (map_bijective k a Y _).injective ?_⟩⟩
  · rw [Functor.map_comp,h,l,i.hom_inv_id,(K).map_id]
  · rw [Functor.map_comp,h,l,i.inv_hom_id,(K).map_id]

variable [F.Additive]

theorem trivializes_iff (X : C) : IsSumOfTensorUnits ((J).obj X) ↔ tensorKernel F X := by
  constructor
  · rintro ⟨n,⟨j⟩⟩
    obtain ⟨i⟩ := (free_iso_iff k a X _).mp ⟨j ≪≫ (mapSumOfTensorUnitsIso (J) n).symm⟩
    exact ⟨n,⟨i ≪≫ mapSumOfTensorUnitsIso F n⟩⟩
  · rintro ⟨n,⟨i⟩⟩
    obtain ⟨j⟩ := (free_iso_iff k a X _).mpr ⟨i ≪≫ (mapSumOfTensorUnitsIso F n).symm⟩
    exact ⟨n,⟨j ≪≫ mapSumOfTensorUnitsIso (J) n⟩⟩

theorem normal_iff_self :
    IsNormalTensorFunctor F ↔ IsSumOfTensorUnits ((J).obj (A)) :=
  (IsNormalTensorFunctor.iff_right k (leftFromRight a).2 a).trans
    (trivializes_iff k a (A)).symm

end

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {R : D ⥤ C} (a : F ⊣ R)

include a

theorem kernel_le (P : ObjectProperty C) (p : IsTensorSubcategory P) (h : P (R.obj (𝟙_ D))) :
    tensorKernel F ≤ P := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  rintro X ⟨n,⟨j⟩⟩
  let i := a.unit.app X ≫ (R.mapIso j ≪≫ R.mapBiproduct _).hom
  exact p.subquotient ⟨X,i,𝟙 X,inferInstance,inferInstance⟩ (p.sum _ fun _ => h)

/-- In the normal case the kernel is the smallest tensor subcategory containing A. -/
theorem kernel_generated (h : IsNormalTensorFunctor F) (P : ObjectProperty C)
    (p : IsTensorSubcategory P) : tensorKernel F ≤ P ↔ P (R.obj (𝟙_ D)) :=
  ⟨fun le => le _ ((IsNormalTensorFunctor.iff_right k (leftFromRight a).2 a).mp h),
    kernel_le k a P p⟩

end TensorFunctor
end CatLib
