/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:10:01 +08:00
-/
module

public import CatLib.FusionCategory.CondensationTransport
public import CatLib.FusionCategory.DominantComparison
public import CatLib.FusionCategory.DominantLocalImage
public import CatLib.FusionCategory.FlattenExtension

/-! # Condensation after a dominant braided tensor functor

Let `F : C ⥤ D` be dominant, with right adjoint `R`. For any étale
algebra `B` in `D`, condensation at `B` agrees with condensation at
`R(B)` in `C`. The right adjoint gives this equivalence directly. More
generally, a monoidal comparison with the forgetful functor allows
one to use base change, sequential condensation and restriction.
Connectedness of `B` is not required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

section Comparison
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {A : C} [MonObj A] [IsCommMonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    (E : LinearBraidedEquivalence k D (LocalModules A))
    {R : D ⥤ C} [R.LaxMonoidal]
    (f : R ≅ E.equiv.functor ⋙ LocalModules.forget A) [f.hom.IsMonoidal]
    (B : D) [MonObj B] [IsCommMonObj B]

/-- A monoidal identification with the forgetful functor identifies
the image of each algebra with the corresponding ambient algebra. -/
def LocalModules.ambientComparison :
    R.mapMon.obj (Mon.mk B) ≅
      ((LocalModules.ambientAlgebra A).obj (E.equiv.functor.mapCommMon.obj (CommMon.mk B))).toMon :=
  (Functor.mapMonNatIso f).app (Mon.mk B) ≪≫
    (Functor.mapMonCompIso (F := E.equiv.functor) (G := LocalModules.forget A)).app (Mon.mk B)

include ha f in
/-- Flattening after a braided equivalence with local modules. -/
theorem LocalModules.flatten_of_comparison
    (sep : IsSeparableAlgebraObject B) [IsCommMonObj (R.mapMon.obj (Mon.mk B)).X] :
    Nonempty (LinearBraidedEquivalence k (LocalModules B)
      (LocalModules (R.mapMon.obj (Mon.mk B)).X)) := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let T := E.equiv.functor.mapCommMon.obj (CommMon.mk B)
  let := T.comm
  let J : LinearBraidedEquivalence k (LocalModules B) (LocalModules T.X) :=
    E.condensationEquivalence sep (Iso.refl _)
  let V := (LocalModules.ambientAlgebra A).obj T
  let := V.comm
  let i := LocalModules.ambientComparison E f B
  let p : (R.mapMon.obj (Mon.mk B)).X ⟶ V.X := i.hom.hom
  have : IsMonHom p := i.hom.isMonHom_hom
  have : IsIso p := (Mon.forget C).map_isIso i.hom
  exact ⟨(J.trans (LocalModules.sequentialLinearEquivalence A T k)).trans
    (LocalModules.restrictionEquivalence k p)⟩

end Comparison

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F)

include a dom in
/-- A dominant braided tensor functor and its right adjoint identify
condensation at any étale algebra in the target with condensation
at its right adjoint image in the source. -/
theorem IsDominant.localModules_rightAdjoint {B : D} [MonObj B]
    (h : IsEtaleAlgebraObject B) :
    letI := h.1
    letI := (h.rightAdjoint (k := k) a).1
    Nonempty (LinearBraidedEquivalence k (LocalModules B)
      (LocalModules (R.mapMon.obj (Mon.mk B)).X)) := by
  let := h.1
  let := (h.rightAdjoint (k := k) a).1
  exact ⟨dom.localModuleImage a h⟩

end CatLib
