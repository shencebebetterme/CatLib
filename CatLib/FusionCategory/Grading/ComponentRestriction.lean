/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:08:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InducedDegrees
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
import CatLib.CategoryTheory.Semisimple.EssentialImage

/-!
# Restriction of tensor functors to homogeneous components

A restriction is dominant precisely when the target component is the additive
image of the source component. In particular, for a dominant tensor functor
the induced quotient grading makes each such restriction dominant. This works
also for a grading with empty degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G H C D : Type*} [Field k] [IsAlgClosed k] [Group G] [Group H]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k D G) (δ : FusionGrading k C H) (F : D ⥤ C)
    {g : G} {h : H}

section
variable (w : ∀ X, γ.component k D g X → δ.component k C h (F.obj X))

/-- Restrict a functor to an individual pair of components, even when
the two grading groups differ. -/
def restrictComponent : γ.Component g ⥤ δ.Component h :=
  (δ.component k C h).lift ((γ.component k D g).ι ⋙ F) (fun X => w _ X.property)

instance [F.Additive] : (γ.restrictComponent δ F w).Additive :=
  ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ F.map_add⟩

instance [F.Linear k] : (γ.restrictComponent δ F w).Linear k :=
  ⟨fun f c => ObjectProperty.hom_ext _ (F.map_smul c f.hom)⟩

instance [F.Monoidal] (v : ∀ X, γ.component k D 1 X → δ.component k C 1 (F.obj X)) :
    (γ.restrictComponent δ F v).Monoidal :=
  monoidalLift (δ.component k C 1) ((γ.component k D 1).ι ⋙ F) (fun X => v _ X.property)

variable [F.Additive] [F.Monoidal]
local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)

/-- The abstract additive image of the source component is the actual
target component exactly when its restriction is dominant. -/
theorem dominant_restrictComponent_iff :
    IsDominant (γ.restrictComponent δ F w) ↔
      δ.component k C h = (R).image (γ.component k D g) := by
  let P := γ.component k D g
  let Q := δ.component k C h
  let ss : ∀ Y : δ.Component h, IsFiniteSemisimple Y := fun Y =>
    IsFiniteSemisimple.of_fullyFaithful Q.ι (IsMultifusionCategory.semisimple (k := k) Y.obj)
  rw [isDominant_iff_simples _ ss]
  constructor
  · intro dom
    apply le_antisymm
    · rintro Y hy j ⟨f,hf⟩
      let := mono_of_nonzero_from_simple hf
      let Z : δ.Component h := ⟨j.rep,Q.prop_of_mono f hy⟩
      let : Simple (Q.ι.obj Z) := inferInstanceAs (Simple j.rep)
      let := simple_of_faithful_obj Q.ι Z
      obtain ⟨X,m,hm⟩ := dom Z inferInstance
      have nz : m.hom ≠ 0 := fun z =>
        Simple.not_isZero Z (IsZero.of_mono_eq_zero _ (Q.hom_ext z : m = 0))
      obtain ⟨i,r,t⟩ := TensorConstituents.exists_simple_source k F
        (show (m.hom : j.rep ⟶ F.obj X.obj) ≠ 0 from nz)
      exact ⟨i,(γ.component_simple_rep _ i).mpr (X.property i t),r⟩
    · intro Y hy j t
      obtain ⟨i,hi,r⟩ := hy j t
      exact w _ hi j r
  · intro eq Y sy
    let := δ.simple_underlying Y
    let j := SimpleClass.of Y.obj
    let e : j.rep ≅ Y.obj := SimpleClass.repOfIso _
    have hy : (R).image (γ.component k D g) j.rep :=
      eq ▸ (δ.component k C h).prop_of_iso e.symm Y.property
    obtain ⟨i,hi,m,nm⟩ := ((R).image_rep _ j).mp hy
    let X : γ.Component g := ⟨i.rep,hi⟩
    let f : Y ⟶ (γ.restrictComponent δ F w).obj X := Q.homMk (e.inv ≫ m)
    refine ⟨X,f,mono_of_nonzero_from_simple ?_⟩
    intro z
    have z' : e.inv ≫ m = 0 := congrArg (fun t => Q.ι.map t) z
    exact nm ((cancel_epi e.inv).mp (by rw [z',comp_zero]))

end

variable [F.Additive] [F.Monoidal]
local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
variable [(γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation).Normal]
    (dom : IsDominant F)
local notation "s" => TensorConstituents.surjective_of_dominant k F dom
local notation "d" => inducedGrading γ (R) (s)
local notation "π" => QuotientGroup.mk' (degreeKernel γ (R))

/-- The tensor image of an entire homogeneous object lies in the
quotient degree of each of its simple constituents. -/
theorem induced_component_obj (g : G) (X : D) (hx : γ.component k D g X) :
    (d).component k C ((π) g) (F.obj X) := by
  rintro j ⟨f,hf⟩
  obtain ⟨i,r,t⟩ := TensorConstituents.exists_simple_source k F hf
  exact (γ.induced_degree (R) (s) r).trans (congrArg (π) (hx i t))

/-- Every component maps dominantly to the corresponding component of the
quotient grading. The source grading need not be faithful. -/
theorem induced_component_dominant (g : G) :
    IsDominant (γ.restrictComponent (d) F (γ.induced_component_obj F dom g)) :=
  (γ.dominant_restrictComponent_iff (d) F _).mpr (γ.induced_component (R) (s) g)

theorem induced_neutral_obj (X : D) (hx : γ.component k D 1 X) :
    (d).component k C 1 (F.obj X) := by
  simpa only [map_one] using γ.induced_component_obj F dom 1 X hx

/-- The tensor functor induced on the neutral categories. -/
abbrev inducedNeutral : γ.Component 1 ⥤ (d).Component 1 :=
  γ.restrictComponent (d) F (γ.induced_neutral_obj F dom)

theorem inducedNeutral_dominant : IsDominant (γ.inducedNeutral F dom) := by
  apply (γ.dominant_restrictComponent_iff (d) F _).mpr
  simpa only [map_one] using γ.induced_component (R) (s) 1

end CatLib.FusionGrading
