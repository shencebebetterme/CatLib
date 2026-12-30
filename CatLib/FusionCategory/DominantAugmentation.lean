/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:24:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InverseComparison
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Monoidal.MapAugmentation
public import CatLib.FusionCategory.DominantComparison

/-! # Comparing dominant braided tensor functors by an augmentation

Let F and T have a common source and R be right adjoint to F. If
the targets have the same Frobenius–Perron dimension, a character of
T(R(𝟙)) identifies the targets over the source. This is the comparison
needed for restriction of equivariance.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant
open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal]
    {B : Type*} [Category* B] [FusionCategory k B] [BraidedCategory B]

/-- A character and the correct global dimension suffice to present a
dominant functor up to a linear braided equivalence over the source. -/
theorem equivalence_of_augmentation (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T)
    (χ : T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B)
    (dim : fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k) :
    ∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (F ⋙ E.equiv.functor) T := by
  let A := R.mapMon.obj (Mon.trivial D)
  let ha := induced_condensable (k := k) a
  let tr := induced_transparent a
  let := ha.1.1
  let := RightModules.braidedOfTransparent A.X tr
  let H := dom.rightModuleEquivalence (k := k) a
  let := H.equiv.inverseMonoidal
  let r := (dom.fusionGlobalFPDim_div_induced k a).trans dim
  let K := RightModules.augmentedEquivalence T (A := A.X) tr ha q χ r
  let u := dom.freeIso (k := k) a
  have : u.hom.IsMonoidal := dom.freeIso_monoidal (k := k) a
  have : u.symm.hom.IsMonoidal := inferInstanceAs u.inv.IsMonoidal
  have v : MonoidallyIsomorphic (F ⋙ H.equiv.inverse) (rightModuleMonad A.X).free :=
    ⟨_,compInverseIso_monoidal H.equiv u.symm⟩
  have t : MonoidallyIsomorphic ((rightModuleMonad A.X).free ⋙ K.equiv.functor) T :=
    ⟨_,RightModules.augmentedEquivalence_free_monoidal T (A := A.X) tr ha q χ r⟩
  exact ⟨H.symm.trans K,
    (MonoidallyIsomorphic.assoc F H.equiv.inverse K.equiv.functor).symm.trans
      ((v.whiskerRight K.equiv.functor).trans t)⟩

/-- For dominant braided tensor functors, comparison over the common source
is equivalent to a character and equality of global dimensions. -/
theorem equivalence_iff_augmentation (dom : IsDominant F) (a : F ⊣ R) [a.IsMonoidal]
    (T : C ⥤ B) [T.Braided] [T.Additive] [T.Linear k] (q : IsDominant T) :
    (∃ E : LinearBraidedEquivalence k D B, MonoidallyIsomorphic (F ⋙ E.equiv.functor) T) ↔
      Nonempty (T.mapMon.obj (R.mapMon.obj (Mon.trivial D)) ⟶ Mon.trivial B) ∧
        fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := B) k := by
  constructor
  · rintro ⟨E,i,mi⟩
    let A := R.mapMon.obj (Mon.trivial D)
    let U := E.equiv.functor
    let χ := mapAugmentation (F := F) (U := U) (V := F) (G := U) (𝟙 (F ⋙ U)) A
      (a.mapMon.counit.app (Mon.trivial D))
    exact ⟨⟨(Functor.mapMonNatTrans i.inv).app A ≫
      (Functor.mapMonCompIso (F := F) (G := U)).hom.app A ≫ χ⟩,
      fusionGlobalFPDim_equivalence k E.equiv⟩
  · rintro ⟨⟨χ⟩,dim⟩
    exact dom.equivalence_of_augmentation a T q χ dim

end CatLib.IsDominant
