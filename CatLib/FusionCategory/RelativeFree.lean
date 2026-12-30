/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:16:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StageComposition
public import CatLib.FusionCategory.FlattenFree
public import CatLib.FusionCategory.RelativeCondensation

/-! # The free square of relative condensation

After identifying the first local category with a braided model, free
induction at the final algebra becomes free induction at the image of
its relative algebra. This holds on any monoidal input centralizing both
algebras when the relative algebra is transparent.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (u : A ⟶ B) [IsMonHom u] {Z : D} [MonObj Z] [IsCommMonObj Z]
    (E : LinearBraidedEquivalence k (LocalModules A) D)
    (i : E.equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Mon.mk Z)
    {W : Type*} [Category* W] [MonoidalCategory W] (F : W ⥤ C) [F.Monoidal]

theorem relativeCondensationFree
    (tr : ∀ X, Centralizes (F.obj X) A)
    (tr' : ∀ X, Centralizes (F.obj X) B) (tz : ∀ Y, Centralizes Y Z) :
    ∃ e : freeOn F B tr' ⋙ (relativeCondensation ha u E hb i).equiv.functor ≅
      freeOn F A tr ⋙ E.equiv.functor ⋙ freeOn (𝟭 D) Z tz, e.hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let L := fromExtension u
  let := L.comm
  let h := fromExtension_connectedEtale k A u hb
  have tl (X : LocalModules A) : Centralizes X L.X :=
    (centralizes_map_iff E.equiv.functor X L.X).mp
      (Centralizes.of_iso_right ((Mon.forget D).mapIso i.symm) (tz _))
  obtain ⟨a,ma⟩ := freeInStages_transparent ha u F tr tr' tl
  obtain ⟨b,mb⟩ := E.condensationFree h.1.2 i tl tz
  let c := Iso.refl (freeOn F A tr ⋙ E.equiv.functor)
  let : c.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (freeOn F A tr ⋙ E.equiv.functor)))
  exact ⟨MonoidalQuotient.stageComposition a b c,
    MonoidalQuotient.stageComposition_monoidal a b c⟩

end CatLib.LocalModules
