/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 10:55:14 +08:00
-/
module

public import CatLib.TensorCategory.CanonicalImageDimension
public import CatLib.TensorCategory.ExactSequence.Kernel

/-! # The largest subobject in a full tensor image -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorFunctor
variable (k : Type*) [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : B ⥤ C) [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]

include k in
theorem essImage_eq : i.essImage = subquotientImage i :=
  funext fun X => propext (IsTensorFunctor.subquotientImage_iff k i X).symm

include k in
theorem image_subcategory : IsTensorSubcategory i.essImage := by
  rw [essImage_eq k i]
  exact subquotientImage.isTensorSubcategory k i

variable {i} {G : C ⥤ B} (b : i ⊣ G)

include k in
/-- The counit of a full tensor embedding cuts out the maximal subobject
in the embedded subcategory. -/
theorem mono_counit (X : C) : Mono (b.counit.app X) := by
  let p := b.counit.app X
  apply Abelian.mono_of_kernel_ι_eq_zero
  have h : i.essImage (Limits.kernel p) :=
    (image_subcategory k i).subquotient
      ⟨Limits.kernel p,kernel.ι p,𝟙 _,inferInstance,inferInstance⟩ ⟨_,⟨Iso.refl _⟩⟩
  obtain ⟨Y,⟨e⟩⟩ := h
  obtain ⟨g,hg⟩ := i.map_surjective (e.hom ≫ kernel.ι p)
  have z : g = 0 := by
    apply (b.homEquiv Y X).symm.injective
    rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,hg,i.map_zero,zero_comp,assoc]
    exact (congrArg (e.hom ≫ ·) (kernel.condition p)).trans comp_zero
  apply (cancel_epi e.hom).mp
  rw [comp_zero]
  exact hg.symm.trans (by rw [z,i.map_zero])

include k in
theorem counit_iso_iff (X : C) : IsIso (b.counit.app X) ↔ i.essImage X := by
  refine ⟨fun _ => ⟨G.obj X,⟨asIso (b.counit.app X)⟩⟩,?_⟩
  rintro ⟨Y,⟨e⟩⟩
  have := mono_counit k b X
  have := epi_of_epi_fac ((b.homEquiv Y X).symm_apply_apply e.hom)
  exact isIso_of_mono_of_epi _

end TensorFunctor
end CatLib
