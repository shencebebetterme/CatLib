/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:07:52 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.FusionCategory.CondensationTransport
public import CatLib.FusionCategory.ModularExtension.Relative.FreeOn
public import CatLib.FusionCategory.NondegenerateImage

/-! # Transporting free local modules

A braided comparison identifying the two algebras intertwines the free
functors wherever they land in the local categories. The input functor
need only centralize the first algebra on its image.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence
open CategoryTheory MonoidalCategory LocalModules FusionCategory.RelativeProduct
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    (E : LinearBraidedEquivalence k C D)
    {A : C} [MonObj A] [IsCommMonObj A] {B : D} [MonObj B] [IsCommMonObj B]
    (sep : IsSeparableAlgebraObject A)
    (i : E.equiv.functor.mapMon.obj (Mon.mk A) ≅ Mon.mk B)

local notation "N" => E.condensationEquivalence (A := A) (B := B) sep i

section
variable {W : Type*} [Category* W] [MonoidalCategory W]

/-- The chosen transport of algebras carries free generators to free
generators. -/
theorem transportFree {F : W ⥤ C} [F.LaxMonoidal]
    {M : W ⥤ LocalModules A} [M.LaxMonoidal] (h : IsFreeOn F A M) :
    IsFreeOn (F ⋙ E.equiv.functor) B (M ⋙ (N).equiv.functor) := by
  let f : B ⟶ E.equiv.functor.obj A := i.inv.hom
  let : IsMonHom f := i.inv.isMonHom_hom
  let : IsIso f := (Mon.forget D).map_isIso i.inv
  let := mapBraided E.equiv.functor sep
  let := restrictScalarsBraided f
  exact ((h.map sep E.equiv.functor).restrictScalars f).of_iso_right
    (Functor.associator M (LocalModules.map E.equiv.functor A) (restrictScalars f))

variable (F : W ⥤ C) [F.Monoidal] (h : ∀ X, Centralizes (F.obj X) A)

include i h in
omit [F.Monoidal] [IsCommMonObj A] [IsCommMonObj B] [MonoidalCategory W] in
/-- The local condition is preserved by the comparison of algebras. -/
theorem centralizes_algebra_image (X : W) :
    Centralizes ((F ⋙ E.equiv.functor).obj X) B :=
  Centralizes.of_iso_right ((Mon.forget D).mapIso i)
    ((centralizes_map_iff E.equiv.functor (F.obj X) A).mpr (h X))

/-- Free modules on any centralizing image are preserved monoidally. -/
theorem freeOn_transport :
    ∃ e : freeOn F A h ⋙ (N).equiv.functor ≅
      freeOn (F ⋙ E.equiv.functor) B (E.centralizes_algebra_image i F h),
      e.hom.IsMonoidal :=
  (E.transportFree sep i (IsFreeOn.free h)).exists_iso (IsFreeOn.free _)

end

/-- The free square for a transparent algebra commutes up to a monoidal
natural isomorphism. -/
theorem condensationFree (tr : ∀ X : C, Centralizes X A) (tr' : ∀ Y : D, Centralizes Y B) :
    ∃ e : freeOn (𝟭 C) A tr ⋙ (N).equiv.functor ≅
      E.equiv.functor ⋙ freeOn (𝟭 D) B tr', e.hom.IsMonoidal := by
  have a := E.transportFree sep i (IsFreeOn.free (t := 𝟭 C) tr)
  have b := (IsFreeOn.free (t := 𝟭 D) tr').comp E.equiv.functor
  let : (Functor.leftUnitor E.equiv.functor).symm.hom.IsMonoidal :=
    inferInstanceAs (Functor.leftUnitor E.equiv.functor).inv.IsMonoidal
  let : (Functor.rightUnitor E.equiv.functor).symm.hom.IsMonoidal :=
    inferInstanceAs (Functor.rightUnitor E.equiv.functor).inv.IsMonoidal
  exact (a.of_iso_left (Functor.leftUnitor E.equiv.functor).symm).exists_iso
    (b.of_iso_left (Functor.rightUnitor E.equiv.functor).symm)

end CatLib.LinearBraidedEquivalence
