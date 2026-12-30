/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:11:48 +08:00
-/
module

public import CatLib.FusionCategory.FlattenExtension
public import CatLib.FusionCategory.FreeTransport

/-! # Extension and induction in stages

For an algebra extension, a free module over the relative algebra on a
free module over the first algebra is free over the final algebra.
The comparison works on any tensor functor with centralizing image.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCategory.RelativeProduct
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A B : C}
    [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (u : A ⟶ B) [IsMonHom u]
    {W : Type*} [Category* W] [MonoidalCategory W]

local notation "L" => fromExtension u
local notation "R" => flattenExtension ha u

/-- Relative freeness and freeness over the base imply absolute freeness
after flattening along the specified algebra map. -/
theorem flattenFree {F : W ⥤ C} [F.LaxMonoidal] {M : W ⥤ LocalModules A}
    [M.LaxMonoidal] (h : IsFreeOn F A M) :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ (N : W ⥤ LocalModules (L).X) [N.LaxMonoidal], IsFreeOn M (L).X N →
      IsFreeOn F B (N ⋙ (R).equiv.functor) := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  intro N t g
  let : IsCommMonObj (L).toMon.X := (L).comm
  let : IsCommMonObj (L).X := (L).comm
  let d : Under (CommMon.mk A) := Under.mk
    (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  let V := (ambientAlgebra A).obj (L)
  let i : V ≅ CommMon.mk B := (Under.forget _).mapIso (fromExtensionIso d)
  let f : B ⟶ V.X := i.inv.hom.hom
  let : IsMonHom f := i.inv.hom.isMonHom_hom
  let : IsIso f := (CommMon.forget C).map_isIso i.inv
  let := V.comm
  let := restrictScalarsBraided f
  let := flattenBraided A (L)
  have z : IsFreeOn F V.X (N ⋙ flattenLocal A (L)) := h.stage (B := (L).X) (K := N) g
  exact (z.restrictScalars f).of_iso_right
    (Functor.associator N (flattenLocal A (L)) (restrictScalars f))

/-- The inverse flattening carries free objects to free objects over the
relative algebra, with their coherent tensor structure. -/
theorem freeInStages (F : W ⥤ C) [F.Monoidal]
    (tr : ∀ X, Centralizes (F.obj X) A)
    (tr' : ∀ X, Centralizes (F.obj X) B) :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∀ (N : W ⥤ LocalModules (L).X) [N.LaxMonoidal],
      IsFreeOn (freeOn F A tr) (L).X N →
      ∃ e : freeOn F B tr' ⋙ (R).symm.equiv.functor ≅ N, e.hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  intro N m g
  let J := (R).equiv
  let : J.inverse.Monoidal := J.inverseMonoidal
  let : J.unitIso.hom.IsMonoidal := inferInstanceAs J.unit.IsMonoidal
  obtain ⟨b,mb⟩ := (IsFreeOn.free tr').exists_iso (flattenFree ha u (IsFreeOn.free tr) N g)
  let c : freeOn F B tr' ⋙ J.inverse ≅ N :=
    Functor.isoWhiskerRight b J.inverse ≪≫
      Functor.associator N J.functor J.inverse ≪≫
      Functor.isoWhiskerLeft N J.unitIso.symm ≪≫ Functor.rightUnitor N
  have mc : c.hom.IsMonoidal := by
    simp only [c,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  exact ⟨c,mc⟩

/-- With transparent relative algebra, the second step can use the
free functor on every local module of the first step. -/
theorem freeInStages_transparent (F : W ⥤ C) [F.Monoidal]
    (tr : ∀ X, Centralizes (F.obj X) A)
    (tr' : ∀ X, Centralizes (F.obj X) B)
    (tl : ∀ X, Centralizes X (L).X) :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∃ e : freeOn F B tr' ⋙ (R).symm.equiv.functor ≅
      freeOn F A tr ⋙ freeOn (𝟭 (LocalModules A)) (L).X tl, e.hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let M := freeOn F A tr
  let j := (Functor.rightUnitor M).symm
  let : j.hom.IsMonoidal := inferInstanceAs (Functor.rightUnitor M).inv.IsMonoidal
  exact freeInStages ha u F tr tr' _
    (((IsFreeOn.free (t := 𝟭 (LocalModules A)) tl).comp M).of_iso_left j)

end CatLib.LocalModules
