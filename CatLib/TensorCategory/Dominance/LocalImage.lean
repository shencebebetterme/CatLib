/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:06:53 +08:00
-/
module

public import CatLib.TensorCategory.Dominance.ModuleImage
public import CatLib.CategoryTheory.Monoidal.BraidedEquivalence
public import CatLib.TensorCategory.LocalModule.AdjointMap

/-! # The right adjoint as a braided equivalence on local modules -/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant

open CategoryTheory TensorFunctor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D]

/-- Every tensorator of the right adjoint is epic. -/
theorem epi_tensorator {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F) (X Y : D) : Epi (Functor.LaxMonoidal.μ R X Y) := by
  let := dom.faithful_rightAdjoint a
  let := dom.preservesEpis_rightAdjoint k a
  exact epi_tensorator_of_adjoint a X Y

variable [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
    (B : D) [MonObj B] [IsCommMonObj B]

include a dom in
/-- The right adjoint identifies the canonical balanced tensor products
on local modules. -/
theorem localModuleImage_lift :
    letI := laxBraidedRightAdjoint a
    letI : IsCommMonObj (R.obj B) := rightAdjoint_comm a B
    LocalModules.IsLaxLift (LocalModules.map R B) := by
  let := laxBraidedRightAdjoint a
  let := rightAdjoint_comm a B
  let := dom.rightModuleImageMonoidal (k := k) a B
  exact LocalModules.isLaxLift_of_moduleTensorator R B fun M N =>
    inferInstanceAs
      (IsIso (Functor.LaxMonoidal.μ (RightModules.laxImage R (Mon.mk B)) M.obj N.obj))

/-- For any commutative algebra in a finite multitensor target, the given right adjoint
restricts to a braided equivalence on local modules. -/
def braidedLocalModuleImage :
    letI := rightAdjoint_comm a B
    BraidedEquivalence (LocalModules B)
      (LocalModules (R.mapMon.obj (Mon.mk B)).X) := by
  letI := rightAdjoint_comm a B
  letI := laxBraidedRightAdjoint a
  letI : (RightModules.mapAlgebra R B).IsEquivalence :=
    dom.laxImage_rightAdjoint (k := k) a B
  letI := dom.faithful_rightAdjoint a
  letI (X : D) := dom.epi_tensorator (k := k) a X B
  letI := LocalModules.map_isEquivalence_of_moduleMap R B
  exact {
    equiv := (LocalModules.map R B).asEquivalence
    braided := LocalModules.mapBraidedOfLaxLift R (dom.localModuleImage_lift (k := k) a B) }

/-- The comparison with the original right adjoint is the identity
on underlying objects. -/
def localModuleImageForgetIso :
    letI := rightAdjoint_comm a B
    LocalModules.forget B ⋙ R ≅
      (dom.braidedLocalModuleImage (k := k) a B).equiv.functor ⋙
        LocalModules.forget (R.mapMon.obj (Mon.mk B)).X := by
  letI := laxBraidedRightAdjoint a
  exact LocalModules.mapForgetIso R B

theorem localModuleImageForgetIso_monoidal :
    letI := rightAdjoint_comm a B
    NatTrans.IsMonoidal (dom.localModuleImageForgetIso (k := k) a B).hom := by
  let := rightAdjoint_comm a B
  let := laxBraidedRightAdjoint a
  exact LocalModules.mapForgetIso_monoidal R B (dom.localModuleImage_lift (k := k) a B)

/-- The same equivalence is linear when the given tensor functor is linear. -/
def localModuleImage [F.Linear k] :
    letI := rightAdjoint_comm a B
    LinearBraidedEquivalence k (LocalModules B)
      (LocalModules (R.mapMon.obj (Mon.mk B)).X) := by
  letI := rightAdjoint_comm a B
  letI := laxBraidedRightAdjoint a
  letI := (adjunction_additive a).2
  letI := linear_of_left_adjoint k a
  let e := dom.braidedLocalModuleImage (k := k) a B
  exact {
    equiv := e.equiv
    braided := e.braided
    additive := LocalModules.map_additive R B
    linear := LocalModules.map_linear R B k }

end CatLib.IsDominant
