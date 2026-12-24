/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:24:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteMugerCriterion
public import CatLib.TensorCategory.SubcategoryDimension
public import CatLib.TensorCategory.Center.RelativeDominance
public import CatLib.TensorCategory.Center.BraidingPeriod
public import CatLib.TensorCategory.Factorization.Exhaustion

/-! # Müger centralizers as intersections of relative central sections -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
    {S : ObjectProperty C} (h : IsTensorSubcategory S)

namespace RelativeCenter
open FusionCenter
local instance add {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    [Preadditive A] [MonoidalPreadditive A] : (Center.ofBraided A).Additive where
  map_add := by intros; exact Center.ext _ _ rfl

variable {D : Type (u+1)} [Category.{u} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

omit [IsAlgClosed k] in
theorem positive_tensor : IsTensorFunctor k (positive F) := by
  let := section_tensor k C
  let := restrict_isTensorFunctor k F
  exact {
    exactSeq := fun _ h => IsTensorFunctor.exactSeq (k := k) (F := restrict F) _
      (IsTensorFunctor.exactSeq (k := k) (F := Center.ofBraided C) _ h) }

omit [IsAlgClosed k] in
theorem common_iff (X : C) : (negative F).essImage ((positive F).obj X) ↔
    ∀ U, Centralizes X (F.obj U) := by
  constructor
  · rintro ⟨Y,⟨e⟩⟩
    exact centralizes_of_sectionIso F e.symm
  · exact fun a => ⟨X,⟨(sectionIso F X a).symm⟩⟩

include h in
omit [IsAlgClosed k] in
theorem common_eq :
    letI := h.isMonoidal
    (fun X => (negative S.ι).essImage ((positive S.ι).obj X)) = braidedCentralizer S := by
  let := h.isMonoidal
  funext X
  rw [common_iff]
  exact propext ⟨fun g Y y => g ⟨Y,y⟩,fun g Y => g Y.obj Y.property⟩

include h in
theorem centralizer_tensor : IsTensorSubcategory (braidedCentralizer S) := by
  let := h.isMonoidal
  let := h.rigidCategory
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let := finiteTensorOfAdjunction k S.ι (RelativeEnd.finiteAdjunction k h).2
  let : (positive S.ι).Additive := ⟨by intros; rfl⟩
  let : (negative S.ι).Additive := ⟨by intros; rfl⟩
  let : (negative S.ι).Monoidal := by unfold negative; infer_instance
  let := positive_tensor k S.ι
  let : IsTensorFunctor k (negative S.ι) := @positive_tensor k _ C _ _ (reverseBraiding C) _ _ _ S.ι _
  let := (fullyFaithfulNegative S.ι).full
  rw [← common_eq k h]
  exact (TensorFunctor.image_subcategory k (negative S.ι)).pullback (positive S.ι)

variable {P : Type (u+1)} [Category.{u} P] [FiniteTensorCategory k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P)

include h in
theorem sections_exhaust (e : IsFactorizable k C T) :
    letI := h.isMonoidal
    letI := h.rigidCategory
    letI := h.finiteTensorCategory k
    letI := finiteTensorOfAdjunction k S.ι (RelativeEnd.finiteAdjunction k h).2
    ∀ Z, FiniteFactorization.Orbit (k := k) (positive S.ι) (negative S.ι) Z := by
  let := h.isMonoidal
  let := h.rigidCategory
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let := finiteTensorOfAdjunction k S.ι (RelativeEnd.finiteAdjunction k h).2
  intro Z
  obtain ⟨W,w⟩ := RelativeEnd.dominant_restrict k h Z
  obtain ⟨⟨X,Y⟩,p,hp⟩ := BraidingPeriod.pair_epi k C T e W
  let R := restrict S.ι
  let m := Functor.Monoidal.μIso R ((Center.ofBraided C).obj X) ((reverseBraided (A:=C)).obj Y)
  have ep : Epi (R.map p) := inferInstance
  have ep' : Epi (m.hom ≫ R.map p) := by infer_instance
  exact ⟨X,Y,w.trans ⟨_,𝟙 _,m.hom ≫ R.map p,inferInstance,ep'⟩⟩

/-- Shimizu (4.7), with the dimension of the centralizer computed
intrinsically in its own finite tensor category. -/
theorem centralizer_dimension (e : IsFactorizable k C T) :
    h.fpDimension k * (centralizer_tensor k h).fpDimension k = globalFPDim k C := by
  let := h.isMonoidal
  let := h.rigidCategory
  let := h.finiteTensorCategory k
  let := h.isTensorFunctor_inclusion k
  let := finiteTensorOfAdjunction k S.ι (RelativeEnd.finiteAdjunction k h).2
  let : (positive S.ι).Additive := ⟨by intros; rfl⟩
  let : (negative S.ι).Additive := ⟨by intros; rfl⟩
  let : (negative S.ι).Monoidal := by unfold negative; infer_instance
  let := positive_tensor k S.ι
  let : IsTensorFunctor k (negative S.ι) := @positive_tensor k _ C _ _ (reverseBraiding C) _ _ _ S.ι _
  let := (fullyFaithfulPositive S.ι).full
  let := (fullyFaithfulNegative S.ι).full
  have dim := FiniteFactorization.dimension_of_exhaustion (sections_exhaust k h T e)
  have d := globalFPDim_eq k S.ι (RelativeEnd.finiteAdjunction k h).2
    (RelativeEnd.inductionHomEquiv k h)
  have eq : FiniteFactorization.commonDim k (positive S.ι) (negative S.ι) =
      (centralizer_tensor k h).fpDimension k :=
    IsTensorSubcategory.fpDimension_congr k
      ((TensorFunctor.image_subcategory k (negative S.ι)).pullback (positive S.ι))
      (centralizer_tensor k h) (common_eq k h)
  rw [d,eq] at dim
  apply mul_left_cancel₀ (QuasiTensorStructure.global_dimension_pos (D := C) k).ne'
  rw [dim,mul_comm (globalFPDim k S.FullSubcategory),mul_assoc]
  rfl

include h in
/-- Shimizu (4.8). Taking the centralizer twice recovers the original
full tensor subcategory, including its nonsimple objects. -/
theorem double_centralizer (e : IsFactorizable k C T) :
    braidedCentralizer (braidedCentralizer S) = S := by
  let a := centralizer_tensor k h
  let b := centralizer_tensor k a
  have le : S ≤ braidedCentralizer (braidedCentralizer S) :=
    fun X x Y y => (y X x).symm
  apply ((h.fpDimension_inclusion k b le).2.mp ?_).symm
  apply mul_left_cancel₀ (a.fpDimension_pos k).ne'
  rw [mul_comm _ (h.fpDimension k),centralizer_dimension k h T e]
  exact (centralizer_dimension k a T e).symm

end RelativeCenter
end CatLib
