/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralExtension
public import CatLib.CategoryTheory.Monoidal.CrossingSquare
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Extending a central inclusion from homogeneous test objects

The central inclusion of the neutral component is determined on homogeneous
objects. Its hexagons may also be checked there, by testing the two sides
on maps from simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)

/-- The crossing of a neutral object with any homogeneous test object. -/
structure NeutralCrossing where
  iso (X : γ.Component 1) {g : G} {M : C} (m : γ.component k C g M) : X.obj ⊗ M ≅ M ⊗ X.obj
  natural (X : γ.Component 1) {g : G} {M N : C}
      (m : γ.component k C g M) (n : γ.component k C g N) (f : M ⟶ N) :
    X.obj ◁ f ≫ (iso X n).hom = (iso X m).hom ≫ f ▷ X.obj
  charge {X Y : γ.Component 1} (f : X ⟶ Y) {g : G} {M : C} (m : γ.component k C g M) :
    f.hom ▷ M ≫ (iso Y m).hom = (iso X m).hom ≫ M ◁ f.hom
  pair (X : γ.Component 1) {g h : G} {M N : C}
      (m : γ.component k C g M) (n : γ.component k C h N) :
    iso X (γ.tensor_support m n) = crossTests (iso X m) (iso X n)
  tensor (X Y : γ.Component 1) {g : G} {M : C} (m : γ.component k C g M) :
    iso (X ⊗ Y) m = crossProduct (iso X m) (iso Y m)

namespace NeutralCrossing
variable {γ} (b : γ.NeutralCrossing)

/-- Linear extension in the test object. -/
def comparison (X : γ.Component 1) : tensorLeft X.obj ≅ tensorRight X.obj :=
  Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) _ _
    (fun i => b.iso X ((γ.component_simple_rep _ i).mpr rfl))

theorem naturality (X : γ.Component 1) {M N : C} (f : M ⟶ N) :
    CrossingSquare ((b.comparison X).app M) ((b.comparison X).app N) f :=
  (b.comparison X).hom.naturality f

theorem homogeneous (X : γ.Component 1) {g : G} {M : C} (m : γ.component k C g M) :
    (b.comparison X).app M = b.iso X m := by
  apply Iso.ext
  apply Semisimple.map_ext_simple (tensorLeft X.obj) (IsMultifusionCategory.semisimple (k := k) M)
  intro i f
  by_cases hf : f = 0
  · simp [hf]
  have e := m i ⟨f,hf⟩
  subst g
  have r : ((b.comparison X).app i.rep).hom = (b.iso X ((γ.component_simple_rep _ i).mpr rfl)).hom :=
    Semisimple.isoOfSimpleComponents_hom_app k (split_of_isAlgClosed C k)
      (IsMultifusionCategory.semisimple (k := k)) (tensorLeft X.obj) (tensorRight X.obj)
      (fun i => b.iso X ((γ.component_simple_rep _ i).mpr rfl)) i
  exact Eq.trans (b.naturality X f) (by rw [r]; exact (b.natural X _ m f).symm)

theorem comparison_pair (X : γ.Component 1) (M N : C) :
    (b.comparison X).app (M ⊗ N) = crossTests ((b.comparison X).app M) ((b.comparison X).app N) := by
  apply Iso.ext
  apply Semisimple.map_ext_simple (tensorRight N ⋙ tensorLeft X.obj)
    (IsMultifusionCategory.semisimple (k := k) M)
  intro i f
  apply Semisimple.map_ext_simple (tensorLeft i.rep ⋙ tensorLeft X.obj)
    (IsMultifusionCategory.semisimple (k := k) N)
  intro j g
  change X.obj ◁ (i.rep ◁ g) ≫ X.obj ◁ (f ▷ N) ≫ _ = X.obj ◁ (i.rep ◁ g) ≫ X.obj ◁ (f ▷ N) ≫ _
  rw [← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,← tensorHom_def']
  have h := b.naturality X (f ⊗ₘ g)
  have r := (b.naturality X f).tensor (b.naturality X g)
  have hi := (γ.component_simple_rep _ i).mpr rfl
  have hj := (γ.component_simple_rep _ j).mpr rfl
  rw [b.homogeneous X (γ.tensor_support hi hj),b.pair X hi hj,← b.homogeneous X hi,← b.homogeneous X hj] at h
  exact Eq.trans h (Eq.symm r)

/-- The extended half-braiding of each neutral object. -/
def half (X : γ.Component 1) : HalfBraiding X.obj where
  β := (b.comparison X).app
  naturality f := b.naturality X f
  monoidal M N := congrArg Iso.hom (b.comparison_pair X M N)

/-- Extending the crossings preserves their naturality and their tensor law. -/
theorem central : RelativeCenter.IsCentralInclusion (P := γ.component k C 1) b.half := by
  constructor
  · intro X Y f M
    apply Semisimple.map_ext_simple (tensorLeft X.obj) (IsMultifusionCategory.semisimple (k := k) M)
    intro i a
    change X.obj ◁ a ≫ f.hom ▷ M ≫ ((b.comparison Y).app M).hom =
      X.obj ◁ a ≫ ((b.comparison X).app M).hom ≫ M ◁ f.hom
    have h := (γ.component_simple_rep _ i).mpr rfl
    have s := b.naturality X a
    have t := b.naturality Y a
    unfold CrossingSquare at s t
    rw [whisker_exchange_assoc, t, reassoc_of% s, b.homogeneous X h,b.homogeneous Y h,
      ← Category.assoc, b.charge f h, Category.assoc, whisker_exchange]
  · intro X Y M
    apply Semisimple.map_ext_simple (tensorLeft (X ⊗ Y).obj) (IsMultifusionCategory.semisimple (k := k) M)
    intro i a
    have s := b.naturality (X ⊗ Y) a
    have t := crossProduct_natural a (b.naturality X a) (b.naturality Y a)
    rw [b.homogeneous _ ((γ.component_simple_rep _ i).mpr rfl),b.tensor] at s
    rw [b.homogeneous _ ((γ.component_simple_rep _ i).mpr rfl),
      b.homogeneous _ ((γ.component_simple_rep _ i).mpr rfl)] at t
    exact Eq.trans s t.symm

end NeutralCrossing
end CatLib.FusionGrading
