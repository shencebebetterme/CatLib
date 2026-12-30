/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:27:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Pullback
public import CatLib.FusionCategory.Grading.BimoduleProjector
public import CatLib.FusionCategory.Grading.AmbientConstituents

/-!
# Pulling a grading back along a tensor functor

A faithful additive tensor functor pulls back a grading whenever the
homogeneous projections lift. A simple object then has homogeneous
image, even if the image is far from simple. Dominance ensures that the
two gradings have identical support.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Category* D] (γ : FusionGrading k C G)

/-- For a faithful additive functor from a semisimple abelian category,
homogeneity of simple images is also sufficient to lift every projector. -/
theorem liftsDegrees_iff_homogeneous [Abelian D] (ss : ∀ X : D, IsFiniteSemisimple X)
    (F : D ⥤ C) [F.Faithful] [F.Additive] :
    γ.LiftsDegrees F ↔ ∀ i : SimpleClass D, ∃ g, γ.component k C g (F.obj i.rep) := by
  constructor
  · exact fun l i => (l.homogeneous i.rep).exists
  · intro h
    choose d hd using h
    intro g X
    let S := {i | d i = g}
    have t := Semisimple.map_supportProjector_iff ss S
      (fun Y => IsMultifusionCategory.semisimple (k := k) Y) {j | γ.degree j = g} F
    refine ⟨(Semisimple.supportProjector S ss).app X,(t.mpr ?_ X).symm⟩
    intro i j occ
    exact iff_of_eq (congrArg (· = g) (hd i j occ).symm)

variable [FusionCategory k D] (F : D ⥤ C) [F.Faithful] [F.Additive]
variable {γ F} (l : γ.LiftsDegrees F) [Fintype (SimpleClass D)] [F.Monoidal]

namespace LiftsDegrees

/-- The pulled back grading. -/
def grading : FusionGrading k D G :=
  γ.pullbackOfDegrees F (fun i => (l.homogeneous i.rep).exists.choose)
    (fun i => (l.homogeneous i.rep).exists.choose_spec)

theorem rep (i : SimpleClass D) : γ.component k C (l.grading.degree i) (F.obj i.rep) :=
  (l.homogeneous i.rep).exists.choose_spec

theorem map_degreeProjector (g : G) (X : D) :
    F.map ((l.grading.degreeProjector g).app X) = (γ.degreeProjector g).app (F.obj X) :=
  ((γ.degreeProjector_map_iff l.grading F).mpr l.rep g X).symm

/-- The grading is computed on the entire image object. -/
theorem component (g : G) (X : D) :
    l.grading.component k D g X ↔ γ.component k C g (F.obj X) :=
  γ.component_iff_map l.grading F l.rep g X

/-- The grading with the specified homogeneous images is unique. -/
theorem unique (δ : FusionGrading k D G)
    (h : ∀ i : SimpleClass D, γ.component k C (δ.degree i) (F.obj i.rep)) : δ = l.grading := by
  have eq : δ.degree = l.grading.degree :=
    funext fun i => (l.homogeneous i.rep).unique (h i) (l.rep i)
  generalize l.grading = v at *
  cases δ
  cases v
  cases eq
  rfl

/-- Dominance makes every original degree visible. -/
theorem support (dom : IsDominant F) : Set.range l.grading.degree = Set.range γ.degree := by
  ext g
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,h⟩ := TensorConstituents.exists_target k F i
    exact ⟨j,l.rep i j h⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,h⟩ := TensorConstituents.surjective_of_dominant k F dom j
    exact ⟨i,(l.rep i j h).symm⟩

theorem faithful (dom : IsDominant F) (hf : γ.IsFaithful) : l.grading.IsFaithful :=
  fun g => show g ∈ Set.range l.grading.degree by rw [l.support dom]; exact hf g

end LiftsDegrees

/-- Lifting the projectors is precisely the condition for a unique grading
read off from the images of all objects. -/
theorem liftsDegrees_iff_existsUnique_grading (γ : FusionGrading k C G) (F : D ⥤ C)
    [F.Faithful] [F.Additive] [F.Monoidal] :
    γ.LiftsDegrees F ↔ ∃! δ : FusionGrading k D G,
      ∀ g X, δ.component k D g X ↔ γ.component k C g (F.obj X) := by
  constructor
  · intro a
    refine ⟨a.grading,a.component,?_⟩
    exact fun δ h => a.unique δ fun i =>
      (h _ _).mp ((δ.component_simple_rep _ _).mpr rfl)
  · rintro ⟨δ,h,_⟩
    exact (γ.liftsDegrees_iff_homogeneous (fun X => IsMultifusionCategory.semisimple (k := k) X)
      F).mpr fun i => ⟨δ.degree i,(h _ _).mp ((δ.component_simple_rep _ _).mpr rfl)⟩

end CatLib.FusionGrading
