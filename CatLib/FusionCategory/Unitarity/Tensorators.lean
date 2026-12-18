/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:51:18 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Functors
public import CatLib.TensorCategory.Unitary.StandardDuality

/-! # Iterating the positive square of a tensorator -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]

open UnitaryMonoidalCategory
section
variable [DaggerCategory D]
variable {A B E L : D}

/-- Postcompose one map by the positive square on the target of the other. -/
def step (k f : A ⟶ B) := k ≫ dagger f ≫ f

def stepIso (k f : A ≅ B) : A ≅ B where
  hom := step k.hom f.hom
  inv := f.inv ≫ dagger f.inv ≫ k.inv
  hom_inv_id := by
    have h : dagger f.hom ≫ dagger f.inv = 𝟙 _ := by
      rw [← DaggerCategory.dagger_comp,f.inv_hom_id,DaggerCategory.dagger_id]
    simp only [step,Category.assoc,f.hom_inv_id_assoc,reassoc_of% h,k.hom_inv_id]
  inv_hom_id := by
    have h : dagger f.inv ≫ dagger f.hom = 𝟙 _ := by
      rw [← DaggerCategory.dagger_comp,f.hom_inv_id,DaggerCategory.dagger_id]
    simp only [step,Category.assoc,k.inv_hom_id_assoc,reassoc_of% h,f.inv_hom_id]

theorem square {i : A ⟶ B} {j : E ⟶ L} {k f : A ⟶ E} {l g : B ⟶ L}
    (hk : i ≫ l = k ≫ j) (hf : i ≫ g = f ≫ j)
    (hd : dagger i ≫ f = g ≫ dagger j) : i ≫ step l g = step k f ≫ j := by
  have e := congrArg dagger hd
  simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger] at e
  simp only [step,Category.assoc]
  rw [reassoc_of% hk, ← reassoc_of% e, hf]

theorem stitch {k f : A ⟶ B} {l g : B ⟶ E} {t : E ⟶ E}
    (hk : (dagger f ≫ f) ≫ l = l ≫ t) (hg : (dagger f ≫ f) ≫ g = g ≫ t)
    (ht : dagger t = t) :
    step k f ≫ step l g = step (k ≫ l) (f ≫ g) := by
  have e := congrArg dagger hg
  simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,ht] at e
  unfold step
  rw [Category.assoc, ← Category.assoc (dagger f ≫ f), hk, Category.assoc l,
    DaggerCategory.dagger_comp, ← reassoc_of% e]
  simp only [Category.assoc]

theorem step_post (k f : A ⟶ B) (e : B ≅ E) (h : IsUnitaryIso e) :
    step k f ≫ e.hom = step (k ≫ e.hom) (f ≫ e.hom) := by
  unfold IsUnitaryIso at h
  simp only [step,DaggerCategory.dagger_comp,h,Category.assoc,e.hom_inv_id_assoc]

theorem step_pre (k f : B ⟶ E) (e : A ≅ B) (h : IsUnitaryIso e) :
    e.hom ≫ step k f = step (e.hom ≫ k) (e.hom ≫ f) := by
  unfold IsUnitaryIso at h
  simp only [step,DaggerCategory.dagger_comp,h,Category.assoc,e.inv_hom_id_assoc]

theorem step_unit (e : A ≅ B) (h : IsUnitaryIso e) :
    step e.hom e.hom = e.hom := by unfold IsUnitaryIso at h; simp [step,h]
end

theorem map_unitary [DaggerCategory C] [DaggerCategory D] {F : C ⥤ D} (h : PreservesDagger F)
    {X Y : C} {e : X ≅ Y} (u : IsUnitaryIso e) : IsUnitaryIso (F.mapIso e) := by
  change dagger (F.map e.hom) = F.map e.inv
  rw [← h,u]

variable [UnitaryFusionCategory C] [UnitaryFusionCategory D]
variable {F : C ⥤ D} (h : PreservesDagger F) (K M : F.CoreMonoidal)
include h

theorem stitch_left [F.Full] [F.Faithful] {A : D} {X : C} (k f : A ⟶ F.obj X) (Y : C) :
    step k f ▷ F.obj Y ≫ step (K.μIso X Y).hom (M.μIso X Y).hom =
      step (k ▷ F.obj Y ≫ (K.μIso X Y).hom) (f ▷ F.obj Y ≫ (M.μIso X Y).hom) := by
  let t := F.preimage (dagger f ≫ f)
  have eq : F.map t = dagger f ≫ f := F.map_preimage _
  have sa : dagger t = t := by
    apply F.map_injective
    rw [h,eq]
    simp
  rw [show step k f ▷ F.obj Y = step (k ▷ F.obj Y) (f ▷ F.obj Y) by simp [step]]
  apply stitch (t := F.map (t ▷ Y))
  · simpa only [eq,comp_whiskerRight,dagger_whiskerRight] using K.μIso_hom_natural_left t Y
  · simpa only [eq,comp_whiskerRight,dagger_whiskerRight] using M.μIso_hom_natural_left t Y
  · rw [← h,dagger_whiskerRight,sa]

theorem stitch_right [F.Full] [F.Faithful] {A : D} {X : C} (k f : A ⟶ F.obj X) (Y : C) :
    F.obj Y ◁ step k f ≫ step (K.μIso Y X).hom (M.μIso Y X).hom =
      step (F.obj Y ◁ k ≫ (K.μIso Y X).hom) (F.obj Y ◁ f ≫ (M.μIso Y X).hom) := by
  let t := F.preimage (dagger f ≫ f)
  have eq : F.map t = dagger f ≫ f := F.map_preimage _
  have sa : dagger t = t := by
    apply F.map_injective
    rw [h,eq]
    simp
  rw [show F.obj Y ◁ step k f = step (F.obj Y ◁ k) (F.obj Y ◁ f) by simp [step]]
  apply stitch (t := F.map (Y ◁ t))
  · simpa only [eq,whiskerLeft_comp,dagger_whiskerLeft] using K.μIso_hom_natural_right Y t
  · simpa only [eq,whiskerLeft_comp,dagger_whiskerLeft] using M.μIso_hom_natural_right Y t
  · rw [← h,dagger_whiskerLeft,sa]

/-- For a fully faithful dagger functor, the square of one tensorator can
be applied after another. The resulting comparisons still satisfy coherence. -/
def advance [F.Full] [F.Faithful] (h : PreservesDagger F)
    (K M : F.CoreMonoidal) : F.CoreMonoidal where
  εIso := stepIso K.εIso M.εIso
  μIso X Y := stepIso (K.μIso X Y) (M.μIso X Y)
  μIso_hom_natural_left := by
    intro X Y f Z
    refine square (K.μIso_hom_natural_left f Z) (M.μIso_hom_natural_left f Z) ?_
    rw [dagger_whiskerRight,← h,← h,dagger_whiskerRight,M.μIso_hom_natural_left]
  μIso_hom_natural_right := by
    intro X Y Z f
    refine square (K.μIso_hom_natural_right Z f) (M.μIso_hom_natural_right Z f) ?_
    rw [dagger_whiskerLeft,← h,← h,dagger_whiskerLeft,M.μIso_hom_natural_right]
  associativity X Y Z := by
    dsimp only [stepIso]
    rw [← Category.assoc, stitch_left h K M, stitch_right h K M,
      step_pre _ _ _ (associator_unitary _ _ _),
      ← Functor.mapIso_hom, step_post _ _ _ (map_unitary h (associator_unitary _ _ _))]
    simp only [Category.assoc,Functor.mapIso_hom,K.associativity,M.associativity]
  left_unitality X := by
    dsimp only [stepIso]
    rw [← Category.assoc, stitch_left h K M, ← Functor.mapIso_hom,
      step_post _ _ _ (map_unitary h (leftUnitor_unitary _))]
    simp only [Category.assoc,Functor.mapIso_hom,← K.left_unitality,← M.left_unitality,
      step_unit _ (leftUnitor_unitary _)]
  right_unitality X := by
    dsimp only [stepIso]
    rw [← Category.assoc, stitch_right h K M, ← Functor.mapIso_hom,
      step_post _ _ _ (map_unitary h (rightUnitor_unitary _))]
    simp only [Category.assoc,Functor.mapIso_hom,← K.right_unitality,← M.right_unitality,
      step_unit _ (rightUnitor_unitary _)]

end CatLib.Unitary
