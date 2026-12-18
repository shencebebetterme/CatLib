/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:49:20 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.SimpleResolution
public import CatLib.FusionCategory.Unitarity.Transformations
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Unitarizing a linear functor on a semisimple category -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C] [CStarCategory C]
  [Abelian D] [Linear ℂ D] [LocallyFinite ℂ D] [CStarCategory D]

open CStarCategory
variable (F : C ⥤ D) [F.Additive] [F.Linear ℂ]

omit [LocallyFinite ℂ D] in
private theorem simple_map (i j : SimpleClass C) (f : i.rep ⟶ j.rep) :
    F.map (dagger f) = dagger (F.map f) := by
  by_cases h : f = 0
  · simp [h]
  have : IsIso f := (isIso_iff_nonzero f).2 h
  have hij : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  subst j
  obtain ⟨z, rfl⟩ := endomorphism_simple_eq_smul_id ℂ f
  simp

variable (ss : ∀ X : C, IsFiniteSemisimple X)
include ss

/-- A change of metric, characterized on the images of simple summands. -/
theorem metric (X : C) : ∃ e : F.obj X ≅ F.obj X,
    ∀ (i : SimpleClass C) (f : i.rep ⟶ X),
      F.map f ≫ e.hom ≫ dagger e.hom = dagger (F.map (dagger f)) := by
  let P (p : X ⟶ X) := ∃ t : F.obj X ⟶ F.obj X,
    ∀ (i : SimpleClass C) (f : i.rep ⟶ X),
      F.map f ≫ t ≫ dagger t = dagger (F.map (p ≫ dagger f))
  have h : P (𝟙 X) := by
    apply simple_resolution (ss X)
    · exact ⟨0, fun i f => by simp⟩
    · rintro a b ⟨r,hr⟩ ⟨s,hs⟩
      obtain ⟨c,hc⟩ := add_square r s
      refine ⟨c,fun i f => ?_⟩
      rw [← hc, Preadditive.comp_add, hr, hs, Preadditive.add_comp, F.map_add, dagger_add]
    · intro i p
      obtain ⟨t,ht⟩ := comp_dagger_positive (F.map p)
      refine ⟨t,fun j f => ?_⟩
      rw [← ht, ← Category.assoc, ← F.map_comp, Category.assoc,
        ← DaggerCategory.dagger_comp, F.map_comp p, simple_map F j i (f ≫ p)]
      simp
  obtain ⟨t,ht⟩ := h
  simp only [Category.id_comp] at ht
  let L := Linear.rightComp ℂ (F.obj X) t
  have inj : Function.Injective L := by
    intro a b hab
    change a ≫ t = b ≫ t at hab
    have e : a ≫ F.map (𝟙 X) = b ≫ F.map (𝟙 X) := by
      apply simple_resolution (ss X) (fun p => a ≫ F.map p = b ≫ F.map p)
      · simp
      · intro p q hp hq
        rw [F.map_add, Preadditive.comp_add, Preadditive.comp_add, hp, hq]
      · intro i f
        have h' := congrArg dagger (ht i (dagger f))
        simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger] at h'
        rw [F.map_comp, ← h']
        simp only [← Category.assoc,hab]
    simpa using e
  obtain ⟨r,hr⟩ := LinearMap.injective_iff_surjective.mp inj (𝟙 _)
  change r ≫ t = 𝟙 _ at hr
  exact ⟨⟨t,r,inj (show (t ≫ r) ≫ t = 𝟙 _ ≫ t by simp [hr]),hr⟩,ht⟩

/-- Reutter, Proposition 2.3. Every complex linear functor is naturally
isomorphic to a dagger functor. The objects can be kept unchanged. -/
theorem dagger_model :
    ∃ (G : C ⥤ D) (_ : F ≅ G), PreservesDagger G := by
  choose e he using metric F ss
  let G : C ⥤ D := {
    obj := F.obj
    map := fun {X Y} f => (e X).inv ≫ F.map f ≫ (e Y).hom
    map_id := fun X => by simp
    map_comp := fun f g => by simp }
  refine ⟨G,NatIso.ofComponents e (fun f => by simp [G]),?_⟩
  have intertwine {X Y : C} (f : X ⟶ Y) :
      F.map f ≫ (e Y).hom ≫ dagger (e Y).hom =
        (e X).hom ≫ dagger (e X).hom ≫ dagger (F.map (dagger f)) := by
    apply Semisimple.map_ext_simple F (ss X)
    intro i a
    rw [← Category.assoc, ← F.map_comp, he, ← Category.assoc _ _ (dagger (F.map _)), ← Category.assoc,
      he, DaggerCategory.dagger_comp, F.map_comp, DaggerCategory.dagger_comp]
  intro X Y f
  dsimp [G]
  have h := intertwine (dagger f)
  rw [DaggerCategory.dagger_dagger] at h
  simp only [DaggerCategory.dagger_comp]
  apply (cancel_epi (e Y).hom).mp
  simp only [Iso.hom_inv_id_assoc,Category.assoc]
  rw [← Category.assoc (dagger (e Y).hom), ← Category.assoc, ← h]
  simp only [Category.assoc, ← DaggerCategory.dagger_comp, Iso.inv_hom_id,
    DaggerCategory.dagger_id, Category.comp_id]

end CatLib.Unitary
