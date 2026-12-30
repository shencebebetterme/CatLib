/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:11:33 +08:00
-/
module

public import CatLib.CategoryTheory.RetractImage
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-! # Equivalence up to retracts and the Karoubi envelope -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Idempotents
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- The functor on idempotent completions in Chen's Definition of
equivalence up to retracts. -/
abbrev karoubiMap := (functorExtension₂ C D).obj F

/-- Full faithfulness passes to idempotent completions. -/
def karoubiFullyFaithful (ff : F.FullyFaithful) : (karoubiMap F).FullyFaithful where
  preimage {X Y} f := ⟨ff.preimage f.f, by
    apply ff.map_injective
    rw [F.map_comp,F.map_comp,ff.map_preimage]
    exact f.comm⟩
  map_preimage f := Karoubi.hom_ext _ _ (ff.map_preimage _)
  preimage_map f := Karoubi.hom_ext _ _ (ff.preimage_map _)

/-- Full faithfulness can also be read off on the identity idempotents. -/
def fullyFaithfulOfKaroubi (ff : (karoubiMap F).FullyFaithful) : F.FullyFaithful where
  preimage {X Y} f := (ff.preimage (X := (toKaroubi C).obj X) (Y := (toKaroubi C).obj Y)
    ⟨f,by
      change F.map (𝟙 X) ≫ f ≫ F.map (𝟙 Y) = f
      simp⟩).f
  map_preimage f := congrArg Karoubi.Hom.f (ff.map_preimage _)
  preimage_map f := congrArg Karoubi.Hom.f (ff.preimage_map ((toKaroubi C).map f))

/-- Chen, Lemma 3.4(2). Every object of the target is a retract of an
image object, so every idempotent lifts to the source completion. -/
theorem karoubiEquivalence (ff : F.FullyFaithful)
    (dense : ∀ Y : D, ∃ X, Nonempty (Retract Y (F.obj X))) : (karoubiMap F).IsEquivalence := by
  let k := karoubiFullyFaithful F ff
  refine ⟨k.faithful,k.full,⟨fun Y => ?_⟩⟩
  obtain ⟨X,⟨p⟩⟩ := dense Y.X
  have q : Retract Y ((karoubiMap F).obj ((toKaroubi C).obj X)) := by
    refine ⟨⟨Y.p ≫ p.i,?_⟩,⟨p.r ≫ Y.p,?_⟩,?_⟩
    · change Y.p ≫ (Y.p ≫ p.i) ≫ F.map (𝟙 X) = _
      simp [← Category.assoc,Y.idem]
    · change F.map (𝟙 X) ≫ (p.r ≫ Y.p) ≫ Y.p = _
      simp [Category.assoc,Y.idem]
    · apply Karoubi.hom_ext
      change (Y.p ≫ p.i) ≫ p.r ≫ Y.p = Y.p
      simp [Category.assoc,Y.idem]
  exact mem_essImage_of_retract k q

/-- Chen, Lemma 3.4(3). With idempotent complete source, retracts
already lie in the essential image. -/
theorem equivalenceOfRetracts [IsIdempotentComplete C] (ff : F.FullyFaithful)
    (dense : ∀ Y : D, ∃ X, Nonempty (Retract Y (F.obj X))) : F.IsEquivalence := by
  refine ⟨ff.faithful,ff.full,⟨fun Y => ?_⟩⟩
  obtain ⟨_,⟨p⟩⟩ := dense Y
  exact mem_essImage_of_retract ff p

/-- Bijectivity on a Hom set descends along retracts of either variable. -/
theorem map_bijective_of_retracts {X Y A B : C} (u : Retract X A) (v : Retract Y B)
    (h : Function.Bijective (F.map (X := A) (Y := B))) :
    Function.Bijective (F.map (X := X) (Y := Y)) := by
  constructor
  · intro f g e
    have w : u.r ≫ f ≫ v.i = u.r ≫ g ≫ v.i := h.injective (by simp [e])
    simpa using congrArg (fun t => u.i ≫ t ≫ v.r) w
  · intro f
    obtain ⟨t,e⟩ := h.surjective (F.map u.r ≫ f ≫ F.map v.i)
    refine ⟨u.i ≫ t ≫ v.r,?_⟩
    rw [F.map_comp,F.map_comp,e,Category.assoc,← Category.assoc (F.map u.i),← F.map_comp]
    simp [Category.assoc,← F.map_comp]

/-- Chen, Lemma 3.4(1) on Hom sets. The objects satisfying P form
a full subcategory generating C under retracts. -/
theorem bijective_on_retracts (P : C → Prop)
    (dense : ∀ X : C, ∃ Y, P Y ∧ Nonempty (Retract X Y)) :
    (∀ X Y : C, Function.Bijective (F.map (X := X) (Y := Y))) ↔
    (∀ X Y : C, P X → P Y → Function.Bijective (F.map (X := X) (Y := Y))) := by
  refine ⟨fun h X Y _ _ => h X Y,fun h X Y => ?_⟩
  obtain ⟨A,p,⟨u⟩⟩ := dense X
  obtain ⟨B,q,⟨v⟩⟩ := dense Y
  exact map_bijective_of_retracts F u v (h A B p q)

/-- Retract density is also necessary for equivalence after completion. -/
theorem retractsOfKaroubi (eq : (karoubiMap F).IsEquivalence) (Y : D) :
    ∃ X, Nonempty (Retract Y (F.obj X)) := by
  obtain ⟨X,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (karoubiMap F) ((toKaroubi D).obj Y)
  exact ⟨X.X,⟨⟨e.inv.f,e.hom.f,congrArg Karoubi.Hom.f e.inv_hom_id⟩⟩⟩

theorem karoubiEquivalence_iff :
    (karoubiMap F).IsEquivalence ↔ Nonempty F.FullyFaithful ∧
      ∀ Y : D, ∃ X, Nonempty (Retract Y (F.obj X)) :=
  ⟨fun h => ⟨⟨fullyFaithfulOfKaroubi F (Functor.FullyFaithful.ofFullyFaithful _)⟩,
    retractsOfKaroubi F h⟩,fun ⟨⟨ff⟩,d⟩ => karoubiEquivalence F ff d⟩

theorem equivalence_iff_karoubi [IsIdempotentComplete C] :
    F.IsEquivalence ↔ (karoubiMap F).IsEquivalence := by
  rw [karoubiEquivalence_iff]
  refine ⟨fun _ => ⟨⟨Functor.FullyFaithful.ofFullyFaithful _⟩,fun Y => ?_⟩,
    fun ⟨⟨ff⟩,d⟩ => equivalenceOfRetracts _ ff d⟩
  exact ⟨F.objPreimage Y,⟨Retract.ofIso (F.objObjPreimageIso Y).symm⟩⟩

end CatLib
