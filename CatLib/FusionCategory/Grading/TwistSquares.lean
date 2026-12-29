/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:51:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PassageTransport

/-! # Transport of binary marked squares

These proofs use only the tensor bifunctors. This lets us transfer
markings between different choices of associator.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]
  {X Y Z X' Y' Z' m : C} {R S T R' S' T' : D}
  {f : X ≅ X'} {g : Y ≅ Y'} {h : Z ≅ Z'} {r : R ≅ R'} {s : S ≅ S'} {t : T ≅ T'}
  {a : F.obj X ⟶ R} {b : F.obj Y ⟶ S} {c : F.obj Z ⟶ T}
  {a' : F.obj X' ⟶ R'} {b' : F.obj Y' ⟶ S'} {c' : F.obj Z' ⟶ T'}
  (ha : F.map f.hom ≫ a' = a ≫ r.hom)
  (hb : F.map g.hom ≫ b' = b ≫ s.hom)
  (hc : F.map h.hom ≫ c' = c ≫ t.hom)

include ha hb hc in
theorem tensor_marking_change {x : X ⊗ Y ⟶ Z} {y : R ⊗ S ⟶ T}
    {x' : X' ⊗ Y' ⟶ Z'} {y' : R' ⊗ S' ⟶ T'}
    (u : (f.hom ⊗ₘ g.hom) ≫ x' = x ≫ h.hom) (v : (r.hom ⊗ₘ s.hom) ≫ y' = y ≫ t.hom)
    (w : μ F X Y ≫ F.map x ≫ c = (a ⊗ₘ b) ≫ y) :
    μ F X' Y' ≫ F.map x' ≫ c' = (a' ⊗ₘ b') ≫ y' := by
  apply (cancel_epi (F.map f.hom ⊗ₘ F.map g.hom)).mp
  rw [μ_natural_assoc,← F.map_comp_assoc,u,F.map_comp,Category.assoc,hc,
    ← Category.assoc (F.map f.hom ⊗ₘ F.map g.hom),tensorHom_comp_tensorHom,
    ha,hb,← tensorHom_comp_tensorHom,Category.assoc _ _ y',v]
  simpa only [Category.assoc] using congrArg (· ≫ t.hom) w

include ha in
theorem half_marking_change {x : X ⊗ m ⟶ m ⊗ X} {y : R ⊗ F.obj m ⟶ F.obj m ⊗ R}
    {x' : X' ⊗ m ⟶ m ⊗ X'} {y' : R' ⊗ F.obj m ⟶ F.obj m ⊗ R'}
    (u : x ≫ m ◁ f.hom = f.hom ▷ m ≫ x') (v : y ≫ F.obj m ◁ r.hom = r.hom ▷ F.obj m ≫ y')
    (w : mapPair F x ≫ F.obj m ◁ a = a ▷ F.obj m ≫ y) :
    mapPair F x' ≫ F.obj m ◁ a' = a' ▷ F.obj m ≫ y' := by
  have n : F.map f.hom ▷ F.obj m ≫ mapPair F x' = mapPair F x ≫ F.obj m ◁ F.map f.hom := by
    rw [mapPair,mapPair,μ_natural_left_assoc,← F.map_comp_assoc,← u,F.map_comp,
      Category.assoc,Category.assoc,Category.assoc,δ_natural_right]
  apply (cancel_epi (F.map f.hom ▷ F.obj m)).mp
  rw [reassoc_of% n,← whiskerLeft_comp,ha,whiskerLeft_comp,← Category.assoc,w,
    Category.assoc,v,← Category.assoc (F.map f.hom ▷ F.obj m),← comp_whiskerRight,ha,
    comp_whiskerRight,Category.assoc _ _ y']

include ha hb in
theorem passage_marking_change {x : m ⊗ X ⟶ Y ⊗ m} {y : F.obj m ⊗ R ⟶ S ⊗ F.obj m}
    {x' : m ⊗ X' ⟶ Y' ⊗ m} {y' : F.obj m ⊗ R' ⟶ S' ⊗ F.obj m}
    (u : x ≫ g.hom ▷ m = m ◁ f.hom ≫ x') (v : y ≫ s.hom ▷ F.obj m = F.obj m ◁ r.hom ≫ y')
    (w : mapPair F x ≫ b ▷ F.obj m = F.obj m ◁ a ≫ y) :
    mapPair F x' ≫ b' ▷ F.obj m = F.obj m ◁ a' ≫ y' := by
  apply (cancel_epi (F.obj m ◁ F.map f.hom)).mp
  rw [← mapPair_pre_assoc,← u,mapPair_post,Category.assoc,← comp_whiskerRight,hb,
    comp_whiskerRight,← Category.assoc,w,Category.assoc,v,← Category.assoc (F.obj m ◁ F.map f.hom),
    ← whiskerLeft_comp,ha,whiskerLeft_comp,Category.assoc _ _ y']

end CatLib
