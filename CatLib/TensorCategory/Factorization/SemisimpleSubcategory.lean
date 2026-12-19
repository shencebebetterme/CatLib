/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:40:27 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.FusionIntersection
public import CatLib.TensorCategory.TensorSubcategoryPullback

/-! # Dimensions of full fusion subcategories of finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A : Type*} [Category.{v} A]
    [FiniteTensorCategory k A] {S : ObjectProperty A} (s : IsTensorSubcategory S)

include s in
/-- A semisimple tensor subcategory inherits the fusion property. -/
theorem fusion_of_semisimple (ss : ∀ X, S X → IsFiniteSemisimple X) :
    letI := s.finiteTensorCategory k
    IsFusionCategory k S.FullSubcategory := by
  let := s.isMonoidal
  let := s.finiteTensorCategory k
  let := s.isTensorFunctor_inclusion k
  exact { semisimple := fun X => (Exact.semisimple_image (k := k) S.ι X).mp (ss _ X.property) }

theorem fusion_dimension [Fintype (SimpleClass A)] (f : IsFusionCategory k A) :
    globalFPDim k A = ∑ x : SimpleClass A, fpDim k x.rep ^ 2 := by
  rw [globalFPDim_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let P := SimpleProjectiveCovers.choose k A
  let p := P.π x
  let a := P.isCover x
  let : Epi p := a.epi
  let := projective_of_semisimple f.semisimple x.rep
  let u := Projective.factorThru (𝟙 _) p
  have e : u ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let : Epi (u ≫ p) := by rw [e]; infer_instance
  let : Epi u := a.epi_of_comp k u
  let : Mono u := mono_of_mono_fac e
  let := isIso_of_mono_of_epi u
  rw [← fpDim_iso k (asIso u),sq]

include s in
/-- Compute the FP dimension of a fusion subcategory inside a finite
tensor category by summing over the ambient simple classes. -/
theorem subcategory_dimension [Fintype (SimpleClass A)] (ss : ∀ X, S X → IsFiniteSemisimple X) :
    letI := s.finiteTensorCategory k
    globalFPDim k S.FullSubcategory = ∑ x : SimpleClass A with S x.rep, fpDim k x.rep ^ 2 := by
  let := s.isMonoidal
  let := s.finiteTensorCategory k
  let := s.isTensorFunctor_inclusion k
  let := s.preservesFiniteLimits_ι
  let := FiniteAbelianCategory.finite_simples (k := k) (C := S.FullSubcategory)
  let := Fintype.ofFinite (SimpleClass S.FullSubcategory)
  let (x : SimpleClass S.FullSubcategory) := IsTensorFunctor.simple_obj_of_full k S.ι x.rep
  let e := fun x : SimpleClass S.FullSubcategory => SimpleClass.of (S.ι.obj x.rep)
  let u (x) : (e x).rep ≅ S.ι.obj x.rep := SimpleClass.repOfIso _
  rw [fusion_dimension (fusion_of_semisimple (k := k) s ss)]
  refine Finset.sum_bij (fun x _ => e x) (fun x _ => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,s.ofIso (u x) x.rep.property⟩) ?_ ?_ ?_
  · intro x _ y _ eq
    obtain ⟨g⟩ := SimpleClass.of_eq_iff.mp eq
    simpa using SimpleClass.of_eq_iff.mpr ⟨S.ι.preimageIso g⟩
  · intro x hx
    let X : S.FullSubcategory := ⟨x.rep,(Finset.mem_filter.mp hx).2⟩
    let : Simple (S.ι.obj X) := inferInstanceAs (Simple x.rep)
    let := S.ι.simple_of_simple_obj X
    refine ⟨SimpleClass.of X,Finset.mem_univ _,?_⟩
    have a := SimpleClass.of_eq_iff.mpr ⟨S.ι.mapIso (SimpleClass.repOfIso X)⟩
    exact a.trans (SimpleClass.of_rep x)
  · intro x _
    rw [fpDim_iso k (u x),(IsTensorFunctor.toQuasiTensorStructure k S.ι).finiteFPDim_map k]


variable {B C : Type*} [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

/-- The fusion intersection realized as a full subcategory of A. -/
theorem FusionIntersection.category [Fintype (SimpleClass A)] (d : FusionIntersection (k := k) i j) :
    let S : ObjectProperty A := fun X => j.essImage (i.obj X)
    letI := ((TensorFunctor.image_subcategory k j).pullback i).finiteTensorCategory k
    IsFusionCategory k S.FullSubcategory ∧
      globalFPDim k S.FullSubcategory = intersectionDim (k := k) i j := by
  let t := (TensorFunctor.image_subcategory k j).pullback i
  have a (X : A) (x : j.essImage (i.obj X)) : IsFiniteSemisimple X :=
    (Exact.semisimple_image (k := k) i X).mp (d _ ⟨X,⟨Iso.refl _⟩⟩ x)
  exact ⟨fusion_of_semisimple (k := k) t a,subcategory_dimension (k := k) t a⟩

end CatLib.FiniteFactorization
