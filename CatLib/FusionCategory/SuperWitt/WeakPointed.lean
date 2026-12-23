/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:06:43 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.MinimalExtension
public import CatLib.FusionCategory.SuperWitt.DimensionTwo
public import CatLib.FusionCategory.SuperWitt.PointedFactorization
public import CatLib.FusionCategory.Witt.WeakGeneration

/-! # The super-Witt image of a weakly group-theoretical category

In the nonpointed anisotropic case the adjoint subcategory is a copy
of sVec. Its centralizer is the pointed part and represents the image.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Witt.Model k}

/-- A pointed slightly degenerate category comes from an ordinary
pointed class via extension by sVec. -/
theorem pointed_lift (Y : Model k) (pt : IsPointedTensorCategory (C := Y.C)) :
    ∃ P : Witt.Model k, IsPointedTensorCategory (C := P.C) ∧
      classOf Y = baseChange k (Witt.classOf P) := by
  let := SimpleClass.fintype k Y.C
  obtain ⟨S,nd,u,⟨e⟩⟩ := Y.base.exists_pointed_factorization pt
  let := BraidedFusionCategory.ofExisting k S.Category
  let V := Witt.ofCategory k S.Category nd
  refine ⟨V,u,?_⟩
  rw [baseChange_classOf]
  exact (of_equivalence (X := V.tensorSVec) (Y := Y) ((braidedSwap k S.Category (SVec k)).trans e)).symm

theorem pointed_complement [Fintype (SimpleClass X.C)] (an : IsCompletelyAnisotropic k X.C)
    (w : IsWeaklyGroupTheoreticalFusion k X.C) (np : ¬ IsPointedTensorCategory (C := X.C)) :
    ∃ j : LinearBraidedEmbedding k (SVec k) X.C, Complement.sub j = invertibles k X.C := by
  let P := invertibles k X.C
  let R := P.centralizer
  have wa := Witt.weaklyAnisotropic_of_anisotropic (X := X) an
  have ty := wa.generalized w np
  have eq : R = (fusionUniversalGrading k X.C).neutralClasses := by
    apply le_antisymm <;> apply (property_le_iff ..).mp
    all_goals
      unfold R P
      rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,invertibles_property,
        (adjoint_pointed_centralizers (k := k) X.nd).2,← fusionUniversalGrading_neutral k X.C]
      exact le_rfl
  have dim : R.fpDim = 2 := by rw [eq,ty.neutral_fpDim_two k X.nd]
  have sym : R ≤ R.centralizer := by
    refine centralizer_antitone (show R ≤ P from ?_)
    rw [eq]
    exact fun _ hi => ty.invertible_of_neutral k hi
  let := R.inheritedSymmetry sym
  rcases tannakian_or_sVec_of_two k (C := R.Category) dim with tan | h
  · have z := Witt.trivial_tannakian (X := X) an ((R.tannakian_iff sym).mpr tan)
    rw [z,bottom_eq_trivial,fpDim_trivial] at dim
    norm_num at dim
  obtain ⟨e⟩ := h
  let F := e.symm.equiv.functor ⋙ R.property.ι
  let ff := e.symm.equiv.fullyFaithfulFunctor.comp R.property.fullyFaithfulι
  have image : FusionImage.classes k F ff = R := by
    apply le_antisymm
    · intro i h
      obtain ⟨W,⟨a⟩⟩ := (show F.essImage i.rep from h)
      exact (R.simple_rep i).mp (R.property.prop_of_iso a (e.symm.equiv.functor.obj W).property)
    intro i h
    let W : R.Category := ⟨i.rep,(R.simple_rep i).mpr h⟩
    exact ⟨e.equiv.functor.obj W,⟨R.property.ι.mapIso (e.equiv.unitIso.app W).symm⟩⟩
  exact ⟨{F:=F,ff:=ff},(congrArg centralizer image).trans
    (P.doubleCentralizer_of_ambient_nondegenerate X.nd)⟩

/-- Natale, Remark 6.4, with an ordinary pointed lift over the same field. -/
theorem weak_pointed (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    ∃ P : Witt.Model k, IsPointedTensorCategory (C := P.C) ∧
      baseChange k (Witt.classOf X) = baseChange k (Witt.classOf P) := by
  obtain ⟨Y,_,an,h,eq⟩ := Witt.weak_representative (X := X) w
  rw [eq]
  by_cases pt : IsPointedTensorCategory (C := Y.C)
  · exact ⟨Y,pt,rfl⟩
  let := SimpleClass.fintype k Y.C
  obtain ⟨j,hj⟩ := pointed_complement (X := Y) an h pt
  rw [baseChange_eq_complement (U := Y) j]
  exact pointed_lift _ ((Complement.sub j).pointed_iff_le_invertibles.mpr hj.le)

end CatLib.SuperWitt
