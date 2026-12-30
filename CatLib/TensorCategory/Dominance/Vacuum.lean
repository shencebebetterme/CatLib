/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:50:47 +08:00
-/
module

public import CatLib.CategoryTheory.UnderInitial
public import CatLib.TensorCategory.Dominance.LocalImage
public import CatLib.TensorCategory.LocalModule.Unit
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # Condensation at the right-adjoint image of the tensor unit

A dominant braided functor with finite multitensor target is recovered by
condensation at the image of the tensor unit under its right adjoint.
The construction also works in positive characteristic. It does not
require the induced algebra to be separable.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant

open CategoryTheory MonoidalCategory TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultitensorCategory k C] [FiniteMultitensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal]
    (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
local notation "B₀" => CommMon.X (CommMon.trivial D)
local notation "A₀" => R.mapMon.obj (Mon.trivial D)
local notation "h₀" => rightAdjoint_comm a (B₀)

/-- Apply the local-module comparison to the unit algebra. -/
def vacuumEquivalence :
    letI : IsCommMonObj (A₀).X := h₀
    BraidedEquivalence D (LocalModules (A₀).X) := by
  letI : IsCommMonObj (A₀).X := h₀
  exact (LocalModules.unitEquivalence D).trans (dom.braidedLocalModuleImage (k := k) a (B₀))

/-- The underlying functor of the vacuum comparison is the right adjoint. -/
def vacuumForgetIso :
    letI : IsCommMonObj (A₀).X := h₀
    R ≅ (dom.vacuumEquivalence (k := k) a).equiv.functor ⋙
      LocalModules.forget (A₀).X := by
  letI : IsCommMonObj (A₀).X := h₀
  letI := h₀
  let U := (LocalModules.unitEquivalence D).equiv.functor
  let H := (dom.braidedLocalModuleImage (k := k) a (B₀)).equiv.functor
  exact (Functor.leftUnitor R).symm ≪≫
    Functor.isoWhiskerRight (LocalModules.unitForgetIso D) R ≪≫
    Functor.associator U (LocalModules.forget (B₀)) R ≪≫
    Functor.isoWhiskerLeft U (dom.localModuleImageForgetIso (k := k) a (B₀)) ≪≫
    (Functor.associator U H (LocalModules.forget (A₀).X)).symm

theorem vacuumForgetIso_monoidal :
    letI : IsCommMonObj (A₀).X := h₀
    NatTrans.IsMonoidal (dom.vacuumForgetIso (k := k) a).hom := by
  let : IsCommMonObj (A₀).X := h₀
  let := h₀
  let := LocalModules.unitForgetIso_monoidal D
  let := dom.localModuleImageForgetIso_monoidal (k := k) a (B₀)
  simp only [vacuumForgetIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The right-adjoint image of each algebra is the ambient algebra of
its image under the vacuum comparison. -/
def vacuumAlgebraIso :
    letI := laxBraidedRightAdjoint a
    letI : IsCommMonObj (A₀).X := h₀
    R.mapCommMon ≅ (dom.vacuumEquivalence (k := k) a).equiv.functor.mapCommMon ⋙
      LocalModules.ambientAlgebra (A₀).X := by
  letI := laxBraidedRightAdjoint a
  letI : IsCommMonObj (A₀).X := h₀
  letI := dom.vacuumForgetIso_monoidal (k := k) a
  exact Functor.mapCommMonNatIso (dom.vacuumForgetIso (k := k) a) ≪≫ Functor.mapCommMonCompIso

include dom a in
/-- Commutative algebras in the target are equivalent to commutative
algebras under the induced unit. No linearity of the functor is needed. -/
theorem commMon_under :
    letI := laxBraidedRightAdjoint a
    (underInitial R.mapCommMon (IsInitial.ofUnique (CommMon.trivial D))).IsEquivalence := by
  let := laxBraidedRightAdjoint a
  let : IsCommMonObj (A₀).X := h₀
  let E := dom.vacuumEquivalence (k := k) a
  let := inverseBraided E.equiv
  let p := E.equiv.mapCommMon.trans (LocalModules.extensionEquivalence (A₀).X)
  exact underInitial_isEquivalence _ p (dom.vacuumAlgebraIso (k := k) a)

include dom a in
/-- The right adjoint identifies all commutative algebra extensions under
any fixed commutative algebra, including the maps between extensions. -/
theorem commMon_extensions (B : CommMon D) :
    letI := laxBraidedRightAdjoint a
    (Under.post (X := B) R.mapCommMon).IsEquivalence := by
  let := laxBraidedRightAdjoint a
  let := dom.commMon_under (k := k) a
  exact underPost_of_underInitial (F := R.mapCommMon) (IsInitial.ofUnique (CommMon.trivial D)) B

include dom in
/-- A linear dominant braided functor identifies its right adjoint
monoidally with the forgetful functor from local modules. -/
theorem exists_forgetIso [F.Linear k] :
    letI : IsCommMonObj (A₀).X := h₀
    ∃ (E : LinearBraidedEquivalence k D (LocalModules (A₀).X))
      (e : R ≅ E.equiv.functor ⋙ LocalModules.forget (A₀).X), e.hom.IsMonoidal := by
  let : IsCommMonObj (A₀).X := h₀
  let := h₀
  let U : LinearBraidedEquivalence k D (LocalModules (B₀)) := {
    equiv := (LocalModules.unitEquivalence D).equiv
    braided := (LocalModules.unitEquivalence D).braided
    additive := LocalModules.freeOnAdditive (𝟭 D) (B₀) (fun X => Centralizes.unit_right X)
    linear := LocalModules.freeOnLinear k (𝟭 D) (B₀) (fun X => Centralizes.unit_right X) }
  exact ⟨U.trans (dom.localModuleImage (k := k) a (B₀)), dom.vacuumForgetIso (k := k) a,
    dom.vacuumForgetIso_monoidal (k := k) a⟩

end CatLib.IsDominant
