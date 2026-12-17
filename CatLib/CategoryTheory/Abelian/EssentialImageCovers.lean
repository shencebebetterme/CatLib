/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:04:13 +08:00
-/
module

public import CatLib.TensorCategory.FiniteTensor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # Essential surjectivity from projective covers

In the last step of EGNO 4.2.10, the essential image of a power of the
double dual contains every projective cover of a simple. Binary coproducts
then give a presentation of every finite-length object by an object of
the essential image. Fullness lifts the relation map, and preservation
of cokernels realizes the presented object itself.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped ZeroObject

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A full right exact functor is essentially surjective if every object
is a quotient of a functor value. Lift a presentation of the quotient
by first taking another epimorphism onto the kernel. -/
theorem essSurj_of_full_of_quotients (F : C ⥤ D) [F.Full] [PreservesFiniteColimits F]
    (quotients : ∀ Y : D, ∃ (X : C) (p : F.obj X ⟶ Y), Epi p) : F.EssSurj where
  mem_essImage Y := by
    obtain ⟨X, p, ep⟩ := quotients Y
    obtain ⟨Z, q, eq⟩ := quotients (kernel p)
    let f := F.preimage (q ≫ kernel.ι p)
    refine ⟨cokernel f, ⟨PreservesCokernel.iso F f ≪≫
      cokernelIsoOfEq (F.map_preimage (q ≫ kernel.ι p)) ≪≫
      cokernelEpiComp q (kernel.ι p) ≪≫ ?_⟩⟩
    exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι p))
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))

namespace SimpleProjectiveCovers

variable (P : SimpleProjectiveCovers D) (F : C ⥤ D) [PreservesFiniteColimits F]
  (h : ∀ i, F.essImage (P.obj i))

include h in
/-- Strengthen `presentationOfSimpleCovers` by retaining membership of the
presenting projective in the essential image at each induction step. -/
theorem presentation_mem_essImage {Y : D} (finite : HasFiniteLength Y) :
    ∃ Q : ProjectivePresentation Y, F.essImage Q.p := by
  obtain ⟨s⟩ := finite
  induction s with
  | zero z =>
    refine ⟨{ p := _, projective := z.projective, f := 𝟙 _ }, 0, ?_⟩
    exact ⟨(F.map_isZero (isZero_zero C)).iso z⟩
  | snoc S ex simple _ ih =>
    obtain ⟨Q, X, ⟨e⟩⟩ := ih
    let i := SimpleClass.of S.X₃
    obtain ⟨Z, ⟨a⟩⟩ := h i
    have := (P.isCover i).epi
    let R : ProjectivePresentation S.X₃ :=
      { p := P.obj i, f := P.π i ≫ (SimpleClass.repOfIso S.X₃).hom }
    exact ⟨presentationOfShortExact S ex Q R, X ⊞ Z, ⟨F.mapBiprod X Z ≪≫ biprod.mapIso e a⟩⟩

include h in
/-- The projective covers of simples suffice for essential surjectivity in
an abelian length category, even without linearity or finiteness of the
set of simple classes. -/
theorem essSurj_of_mem_essImage_of_finiteLength [F.Full]
    (finite : ∀ Y : D, HasFiniteLength Y) : F.EssSurj := by
  apply essSurj_of_full_of_quotients F
  intro Y
  obtain ⟨Q, X, ⟨e⟩⟩ := P.presentation_mem_essImage F h (finite Y)
  have := Q.epi
  exact ⟨X, e.hom ≫ Q.f, inferInstance⟩

variable (k : Type*) [Field k] [Linear k D] [LocallyFinite k D]

include k in
/-- EGNO 4.2.10, the final presentation argument. The source and target
may be different, and no faithfulness assumption is needed. -/
theorem essSurj_of_mem_essImage (P : SimpleProjectiveCovers D) (F : C ⥤ D)
    [F.Full] [PreservesFiniteColimits F] (h : ∀ i, F.essImage (P.obj i)) : F.EssSurj :=
  P.essSurj_of_mem_essImage_of_finiteLength F h (LocallyFinite.finite_length (k := k))

end SimpleProjectiveCovers
end CatLib
