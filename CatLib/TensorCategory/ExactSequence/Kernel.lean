/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:20:39 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Dominance
public import CatLib.TensorCategory.FiniteSubcategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # The kernel as a full tensor subcategory -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem IsSumOfTensorUnits.tensor {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y : C} (x : IsSumOfTensorUnits X) (y : IsSumOfTensorUnits Y) :
    IsSumOfTensorUnits (X ⊗ Y) := by
  obtain ⟨n,⟨e⟩⟩ := x
  let V := fun _ : Fin n => 𝟙_ C
  exact (IsSumOfTensorUnits.sum (V := fun _ : Fin n => 𝟙_ C ⊗ Y)
    (fun _ => y.iso (λ_ Y).symm)).iso (((tensorRight Y).mapIso e ≪≫
      (tensorRight Y).mapBiproduct V).symm)

namespace TensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}

theorem limits [F.Monoidal] [F.Additive] [IsTensorFunctor k F] : PreservesFiniteLimits F :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
    fun S h => ⟨(IsTensorFunctor.exactSeq (k := k) S h).exact,
      (IsTensorFunctor.exactSeq (k := k) S h).mono_f⟩

theorem colimits [F.Monoidal] [F.Additive] [IsTensorFunctor k F] : PreservesFiniteColimits F :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
    fun S h => ⟨(IsTensorFunctor.exactSeq (k := k) S h).exact,
      (IsTensorFunctor.exactSeq (k := k) S h).epi_g⟩

theorem kernel (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] :
    IsTensorSubcategory (tensorKernel F) where
  unit := IsSumOfTensorUnits.unit.iso (Functor.Monoidal.εIso F)
  sum V h := (IsSumOfTensorUnits.sum (V := F.obj ∘ V) h).iso (F.mapBiproduct V).symm
  subquotient := by
    rintro X Y ⟨A,i,p,m,e⟩ t
    let := limits k (F := F)
    let := colimits k (F := F)
    exact (IsSumOfTensorUnits.subobject k t (F.map i)).quotient k (F.map p)
  tensor {X Y} x y := (IsSumOfTensorUnits.tensor x y).iso (Functor.Monoidal.μIso F X Y)
  dual {X} x := by
    let := mapExactPairing F (ᘁX) X
    let := mapExactPairing F X (Xᘁ)
    exact ⟨IsSumOfTensorUnits.pair.mpr x, IsSumOfTensorUnits.pair.mp x⟩

end TensorFunctor

section
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian D] [MonoidalCategory D] {i : B ⥤ C} {F : C ⥤ D}

theorem TensorExactSequence.of_kernel (h : IsNormalTensorFunctor F)
    (d : DominantBySubobjects F) : TensorExactSequence (tensorKernel F).ι F where
  normal := h
  dominant := d
  full := inferInstance
  faithful := inferInstance
  kernel X := by
    constructor
    · rintro ⟨A,⟨e⟩⟩
      exact IsSumOfTensorUnits.iso A.property (F.mapIso e)
    · exact fun x => ⟨⟨X,x⟩,⟨Iso.refl _⟩⟩

theorem TensorExactSequence.trivial (s : TensorExactSequence i F) (X : B) :
    IsSumOfTensorUnits (F.obj (i.obj X)) :=
  (s.kernel _).mp ⟨X,⟨Iso.refl _⟩⟩

/-- The maximal trivial part of F(X) may be taken in the given
presentation of the kernel. -/
theorem TensorExactSequence.lift (s : TensorExactSequence i F) (X : C) :
    ∃ (A : B) (j : i.obj A ⟶ X), Mono j ∧ Mono (F.map j) ∧
      ∀ f : 𝟙_ D ⟶ F.obj X, ∃ g, g ≫ F.map j = f := by
  obtain ⟨Z,j,m,n,t,h⟩ := s.normal X
  obtain ⟨A,⟨e⟩⟩ := (s.kernel _).mpr t
  refine ⟨A,e.hom ≫ j,inferInstance,by rw [F.map_comp]; infer_instance,fun f => ?_⟩
  obtain ⟨g,rfl⟩ := h f
  exact ⟨g ≫ F.map e.inv, by simp⟩

end
end CatLib
