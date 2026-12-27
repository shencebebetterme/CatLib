/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:19:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedClassification

/-!
# Sector markings in a given graded presentation

A central marking comparison identifies the neutral crossing against
every homogeneous representative. Each representative can therefore
be used to test the action of the crossed grading.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionGrading
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u

section
variable {B H D : Type*} [Category* B] [Category* H] [Category* D]
    [MonoidalCategory H] [MonoidalCategory D]
    {J F : B ⥤ H} {I : H ⥤ D} [I.Monoidal] {K : B ⥤ D}
    {b : ∀ X, HalfBraiding (J.obj X)} {c : ∀ X, HalfBraiding (K.obj X)}
    {i : J ⋙ I ≅ K}

theorem PreservesHalfBraiding.changeSource (w : PreservesHalfBraiding I i b c)
    (e : F ≅ J) (a : ∀ X, HalfBraiding (F.obj X))
    (p : ∀ X m, ((a X).β m).hom ≫ m ◁ e.hom.app X = e.hom.app X ▷ m ≫ ((b X).β m).hom) :
    PreservesHalfBraiding I (Functor.isoWhiskerRight e I ≪≫ i) a c := by
  intro X m
  change _ ≫ _ ≫ _ ≫ I.obj m ◁ (I.map (e.hom.app X) ≫ i.hom.app X) =
    (I.map (e.hom.app X) ≫ i.hom.app X) ▷ I.obj m ≫ _
  rw [whiskerLeft_comp,comp_whiskerRight,Category.assoc,← w X m,μ_natural_left_assoc,
    ← I.map_comp_assoc,← p X m,I.map_comp,Category.assoc,δ_natural_right_assoc]

end

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {B H : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    [Category.{u} H] [MonoidalCategory H]
    (E : BraidedCrossedExtension k G B) (Z : B ⥤ Center H)
    {I : H ⥤ E.total.carrier} [I.Monoidal]
local notation "F" => Z ⋙ Center.forget H
local notation "V" => (F) ⋙ I

theorem BraidedCrossedExtension.sector_marking (i : (V) ≅ E.inclusion)
    (h : PreservesHalfBraiding I i (fun X => (Z.obj X).2) E.markedHalf) :
    SectorCover.Marking E.total.crossing (I := I) Z where
  image m := by
    rw [← E.inclusion_image]
    exact ⟨fun ⟨X,⟨e⟩⟩ => ⟨X,⟨(i.app X).symm ≪≫ e⟩⟩,
      fun ⟨X,⟨e⟩⟩ => ⟨X,⟨i.app X ≪≫ e⟩⟩⟩
  neutral X m p := by
    let q := (E.inclusion_image _).mp (show E.inclusion.essImage (E.inclusion.obj X) from
      ⟨X,⟨Iso.refl _⟩⟩)
    apply (cancel_mono (I.obj m ◁ i.hom.app X)).mp
    rw [← E.total.crossing.neutralIso_left p q]
    change _ = (_ ≫ _ ≫ _) ≫ _
    rw [Category.assoc, Category.assoc]
    exact (h X m).symm

variable [Finite G] [Preadditive H] [Linear k H] [MonoidalPreadditive H] [MonoidalLinear k H]
    {S : HomogeneousSystem k G H}

theorem HomogeneousSystem.Realization.sector_cover (r : S.Realization E.total.grading) :
    E.total.grading.SectorCover S.degree r.functor where
  mul := S.mul
  support := r.preserves
  cover {g m} hm := by
    obtain ⟨x,p,⟨e⟩⟩ := r.exists_preimage ⟨g,m,hm⟩
    exact ⟨x,p,⟨E.total.grading.homogeneousInclusion.mapIso e⟩⟩

end CatLib
