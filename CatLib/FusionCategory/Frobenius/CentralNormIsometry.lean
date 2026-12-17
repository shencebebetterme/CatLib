/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNorm

/-! # Isometries from integral comparisons in Proposition 6.1 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] {p : PivotalStructure C} {Word : C → Prop}
    (s : WordNormBounds p Word) {X Y Z : C}

/-- The isometry test for any lifted structural isomorphism or crossing. -/
theorem isometry (hx : Word X) (hy : Word Y) (hz : Word Z)
    (e : X ≅ Y) (he : s.size e.hom ≤ 1) (hi : s.size e.inv ≤ 1) :
    (∀ f : Z ⟶ X, s.size (f ≫ e.hom) = s.size f) ∧
    (∀ g : Y ⟶ Z, s.size (e.hom ≫ g) = s.size g) := by
  constructor
  · intro f
    refine le_antisymm ((s.comp_le hz hx hy f _).trans
      (mul_le_of_le_one_right bot_le he)) ?_
    have h := (s.comp_le hz hy hx (f ≫ e.hom) _).trans
      (mul_le_of_le_one_right bot_le hi)
    simpa using h
  · intro g
    refine le_antisymm ((s.comp_le hx hy hz _ g).trans
      (mul_le_of_le_one_left bot_le he)) ?_
    have h := (s.comp_le hy hx hz _ (e.hom ≫ g)).trans
      (mul_le_of_le_one_left bot_le hi)
    simpa using h

end

variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]
local notation "T" => SourceMark.tags (dual (k := k) F)

open SourceMark

variable {r : Sizes D}
    {s : WordNormBounds ((SourceMark.tags (dual (k := k) F)).pivot p)
      (SourceMark.tags (dual (k := k) F)).Word}

/-- The first estimate of (6.1) for words marked by their given preimages. -/
theorem Estimates.map (h : Estimates (F := F) (p := p) (w := w) r s) {A B : D} (a : A ⟶ B) :
    s.size (InducedCategory.homMk (F.map a) :
      image (dual (k := k) F) A ⟶ image (dual (k := k) F) B) ≤ r a := by
  have he := h.transfer (X := F.obj A) (Y := F.obj B) ⟨A,Iso.refl _⟩ ⟨B,Iso.refl _⟩ a
  change s.size (InducedCategory.homMk (𝟙 (F.obj A) ≫ F.map a ≫ 𝟙 (F.obj B)) :
    image (dual (k := k) F) A ⟶ image (dual (k := k) F) B) ≤ r a at he
  erw [Category.id_comp, Category.comp_id] at he
  exact he

/-- On arbitrary representatives, any isomorphism admitting an integral
source comparison in both directions is isometric on both sides. -/
theorem Estimates.isometry (h : Estimates (F := F) (p := p) (w := w) r s)
    {X Y : E} (x : SourceMark F X) (y : SourceMark F Y)
    (e : x.src ≅ y.src) (he : r e.hom ≤ 1) (hi : r e.inv ≤ 1)
    {Z : (T).Obj} (hz : (T).Word Z) :
    let u : (T).word x ≅ (T).word y := InducedCategory.isoMk (x.iso.symm ≪≫ F.mapIso e ≪≫ y.iso)
    (∀ f : Z ⟶ (T).word x, s.size (f ≫ u.hom) = s.size f) ∧
    (∀ g : (T).word y ⟶ Z, s.size (u.hom ≫ g) = s.size g) := by
  intro u
  refine CentralNorm.isometry s ((T).word_mem x) ((T).word_mem y) hz u
    ((h.transfer x y _).trans he) ?_
  change s.size (InducedCategory.homMk
    ((y.iso.inv ≫ F.map e.inv) ≫ x.iso.hom) : (T).word y ⟶ (T).word x) ≤ 1
  rw [Category.assoc]
  exact (h.transfer y x _).trans hi

end CatLib.Frobenius.CentralNorm
