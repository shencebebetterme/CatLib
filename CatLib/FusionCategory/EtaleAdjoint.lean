/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:47:13 +08:00
-/
module

public import CatLib.CategoryTheory.AdditiveAdjunction
public import CatLib.FusionCategory.BraidedHomResize
public import CatLib.FusionCategory.Witt.InternalEndSeparability
public import CatLib.TensorCategory.Condensation.AdjointAlgebra
public import CatLib.TensorCategory.Module.ModuleSemisimplicity
public import CatLib.TensorCategory.Module.SeparableReflection
public import CatLib.FusionCategory.EtaleSubcategory

/-! # Étale algebras under a right adjoint

For a braided tensor functor `F` with right adjoint `R`, the algebra
`R(A)` represents endomorphisms of the regular module in the category
of right `A`-modules with scalars restricted along `F`. This proves
separability in characteristic zero. Connectedness follows from the
adjunction and does not require that `F` be fully faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe v
section InternalEnd
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory D]
    {A : D} [MonObj A] {R : D ⥤ C} [R.LaxMonoidal]

variable {F : C ⥤ D} [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal]

include a in
private theorem rightAdjoint_separable_sameHom (h : IsEtaleAlgebraObject A) :
    IsSeparableAlgebraObject (R.mapMon.obj (Mon.mk A)).X := by
  let := h.1
  let T := rightModuleMonad A
  let := leftAction (F ⋙ T.free)
  let j := a.comp T.adj
  have s : IsSeparableAlgebraObject (inducedUnitAlgebra j).X :=
    ModuleInternalHom.separable_endAlgebra k (unitInternalHom j)
      (RightModules.semisimple_of_fusion k h.2)
  exact s.of_monIso (inducedUnitFreeIso a A)

end InternalEnd

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory D]
    {A : D} [MonObj A] {R : D ⥤ C} [R.LaxMonoidal]

section Monoidal
variable {F : C ⥤ D} [F.Monoidal] (a : F ⊣ R) [a.IsMonoidal]

include a in
/-- The right adjoint of a tensor functor sends every étale algebra
to a separable algebra, including disconnected ones. -/
theorem IsEtaleAlgebraObject.rightAdjoint_separable (h : IsEtaleAlgebraObject A) :
    IsSeparableAlgebraObject (R.mapMon.obj (Mon.mk A)).X := by
  let := TensorCategory.small_field k C
  obtain ⟨B,cat,fus,⟨E⟩⟩ := BraidedFusionCategory.exists_model_with_homs.{v} k D
  let := E.equiv.inverseMonoidal
  let := E.equiv.functor.monObjObj A
  have s := rightAdjoint_separable_sameHom (k := k) (a.comp E.equiv.toAdjunction)
    (h.map E.equiv.functor)
  let e : (E.equiv.inverse ⋙ R).mapMon.obj (E.equiv.functor.mapMon.obj (Mon.mk A)) ≅
      R.mapMon.obj (Mon.mk A) :=
    Functor.mapMonCompIso.app _ ≪≫ R.mapMon.mapIso (E.equiv.mapMon.unitIso.app _).symm
  exact s.of_monIso e

end Monoidal

section Braided
variable [BraidedCategory C] {F : C ⥤ D} [F.Braided] (a : F ⊣ R) [a.IsMonoidal]

include a

/-- Étaleness is preserved by a lax monoidal right adjoint to a braided
tensor functor. -/
theorem IsEtaleAlgebraObject.rightAdjoint (h : IsEtaleAlgebraObject A) :
    IsEtaleAlgebraObject (R.mapMon.obj (Mon.mk A)).X := by
  let := h.1
  exact ⟨TensorFunctor.rightAdjoint_comm a A, h.rightAdjoint_separable a⟩

/-- The dimension of the vacuum channel is unchanged by a linear
tensor adjunction. -/
theorem IsConnectedEtaleAlgebraObject.rightAdjoint [F.Linear k]
    (h : IsConnectedEtaleAlgebraObject k A) :
    IsConnectedEtaleAlgebraObject k (R.mapMon.obj (Mon.mk A)).X := by
  refine ⟨h.1.rightAdjoint a, ?_⟩
  let := (adjunction_additive a).1
  exact (LinearAdjunction.unitHomEquiv k a A).finrank_eq.trans h.2

end Braided
end CatLib
