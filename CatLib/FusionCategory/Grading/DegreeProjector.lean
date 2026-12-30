/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:41:57 +08:00
-/
module

public import CatLib.FusionCategory.GradedComponents
public import CatLib.FusionCategory.SubcategoryProjector

/-! # Homogeneous images and degree projectors

An additive functor preserves a grading precisely when it commutes
with each projector, a condition inherited by its adjoints. A faithful
functor lifting the projectors sends simples to homogeneous objects
without any assumptions of semisimplicity on the source.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading

open CategoryTheory Limits MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
    (γ : FusionGrading k C G)

/-- The natural projection onto the summands of degree `g`. -/
abbrev degreeProjector (g : G) : 𝟭 C ⟶ 𝟭 C :=
  simpleSupportProjector k (fun i => γ.degree i = g)

/-- A homogeneous object is fixed by the projection to its own degree
and annihilated by the other degree projections. -/
theorem degreeProjector_of_component {X : C} {d : G} (hX : γ.component k C d X) (g : G) :
    (γ.degreeProjector g).app X = if d = g then 𝟙 X else 0 := by
  apply hom_ext_from_simple k
  intro i f
  by_cases nz : f = 0
  · simp [nz]
  refine (comp_simpleSupportProjector (k := k) (X := X) (fun i => γ.degree i = g) i f).trans ?_
  rw [hX i ⟨f,nz⟩]
  split <;> simp

theorem degreeProjector_eq_id_iff (g : G) (X : C) :
    (γ.degreeProjector g).app X = 𝟙 X ↔ γ.component k C g X :=
  simpleSupportProjector_eq_id_iff _ _

section
variable {D : Type*} [Category* D] (F : D ⥤ C)

/-- Every homogeneous projection on a carrier lifts to an endomorphism. -/
def LiftsDegrees : Prop :=
  ∀ (g : G) (X : D), ∃ p : X ⟶ X, F.map p = (γ.degreeProjector g).app (F.obj X)

variable {γ F} (l : γ.LiftsDegrees F)

include l in
/-- A simple object has homogeneous image, of a unique degree. -/
theorem LiftsDegrees.homogeneous [Preadditive D] [HasKernels D]
    [F.Faithful] [F.PreservesZeroMorphisms] (X : D) [Simple X] :
    ∃! g, γ.component k C g (F.obj X) := by
  obtain ⟨i,f,nf⟩ : ∃ (i : SimpleClass C) (f : i.rep ⟶ F.obj X), f ≠ 0 := by
    by_contra! h
    apply id_nonzero X
    apply F.map_injective
    exact hom_ext_from_simple k (fun i f => by simp [h i f])
  let g := γ.degree i
  obtain ⟨p,hp⟩ := l g X
  have fixed : f ≫ F.map p = f := by
    rw [hp]
    simpa [g] using comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) i f
  have nz : p ≠ 0 := fun z => nf (by simpa [z] using fixed.symm)
  let := isIso_of_hom_simple nz
  have one : p = 𝟙 X := by
    apply (cancel_epi p).mp
    rw [Category.comp_id]
    apply F.map_injective
    rw [Functor.map_comp, hp]
    exact NatTrans.congr_app (simpleSupportProjector_idempotent (k := k) (fun i => γ.degree i = g)) _
  rw [one, F.map_id] at hp
  exact ⟨g,(γ.degreeProjector_eq_id_iff g _).mp hp.symm,fun _ hd => (hd i ⟨f,nf⟩).symm⟩
end

section
variable {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D] [Fintype (SimpleClass D)]
    (δ : FusionGrading l D G) (F : D ⥤ C) [F.Additive]

/-- A functor preserves homogeneous simple images if and only if it
commutes with every degree projector. -/
theorem degreeProjector_map_iff :
    (∀ g X, (γ.degreeProjector g).app (F.obj X) = F.map ((δ.degreeProjector g).app X)) ↔
      ∀ i : SimpleClass D, γ.component k C (δ.degree i) (F.obj i.rep) := by
  constructor
  · intro h i
    rw [← γ.degreeProjector_eq_id_iff,h,
      (δ.degreeProjector_eq_id_iff _ _).mpr ((δ.component_simple_rep _ i).mpr rfl)]
    exact F.map_id _
  · intro h g
    apply (simpleSupportProjector_map_iff (k := l) (l := k) _ _ F).mpr
    intro i j occ
    exact iff_of_eq (congrArg (· = g) (h i j occ).symm)

/-- A faithful graded additive functor detects homogeneity on all objects. -/
theorem component_iff_map [F.Faithful]
    (h : ∀ i : SimpleClass D, γ.component k C (δ.degree i) (F.obj i.rep))
    (g : G) (X : D) : δ.component l D g X ↔ γ.component k C g (F.obj X) := by
  rw [← δ.degreeProjector_eq_id_iff, ← γ.degreeProjector_eq_id_iff,
    (γ.degreeProjector_map_iff δ F).mpr h, ← F.map_id]
  exact F.map_injective.eq_iff.symm

/-- An additive functor is graded if and only if its additive right adjoint is. -/
theorem component_iff_of_adjunction {U : C ⥤ D} [U.Additive] (a : F ⊣ U) :
    (∀ i : SimpleClass D, γ.component k C (δ.degree i) (F.obj i.rep)) ↔
      ∀ j : SimpleClass C, δ.component l D (γ.degree j) (U.obj j.rep) := by
  rw [← γ.degreeProjector_map_iff, ← δ.degreeProjector_map_iff]
  exact forall_congr' (fun g => a.map_end_iff (δ.degreeProjector g) (γ.degreeProjector g))

end

/-- An additive functor preserving the degree of every simple summand
commutes with the projections onto the homogeneous components. -/
theorem degreeProjector_map (F : C ⥤ C) [F.Additive]
    (pres : ∀ i : SimpleClass C, γ.component k C (γ.degree i) (F.obj i.rep))
    (g : G) (X : C) :
    (γ.degreeProjector g).app (F.obj X) = F.map ((γ.degreeProjector g).app X) :=
  (γ.degreeProjector_map_iff γ F).mpr pres g X

end CatLib.FusionGrading
