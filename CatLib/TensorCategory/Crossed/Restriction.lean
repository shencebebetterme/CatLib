/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:20:52 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Basic
public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.TensorCategory.Existence

/-! # Restricting a crossed braiding to a stable tensor subcategory

A full monoidal subcategory preserved by the action inherits the tensor
action. For the induced grading, all crossed braiding diagrams are detected
on the original morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.Monoidal Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

variable {G : Type*} [Group G] {C : Type*} [Category* C]
    [CategoricalGroupAction G C]

/-- A class of objects stable under every group element. -/
def TranslationStable (G : Type*) [Group G] [CategoricalGroupAction G C] (P : ObjectProperty C) :
    Prop := ∀ (g : G) (X : C), P X → P ((act C g).obj X)

namespace TranslationStable
variable {P : ObjectProperty C} (h : TranslationStable G P)
local notation "D" => P.FullSubcategory

/-- Restrict the categorical group action. -/
@[instance_reducible] def action : CategoricalGroupAction G D :=
  fullSubcategoryAction P fun g => h g.as

private theorem reindex {g g' : G} (e : g = g') (X : D) :
    letI := h.action
    ((eqToIso (congrArg (act D) e)).hom.app X).hom =
      (eqToIso (congrArg (act C) e)).hom.app X.obj := by
  subst g'
  rfl

theorem conjugation (a b : G) (X : D) :
    letI := h.action
    ((conjugationIso D a b).hom.app X).hom = (conjugationIso C a b).hom.app X.obj := by
  let := h.action
  simp only [conjugationIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom]
  rw [h.reindex (show a*b = a*b*a⁻¹*a by simp [mul_assoc])]
  rfl

variable [MonoidalCategory C] [P.IsMonoidal]

section
variable [MonoidalGroupAction G C]

@[instance_reducible] def monoidal (g : G) :
    letI := h.action
    (act D g).Monoidal := by
  letI := h.action
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := P.isoMk (εIso (act C g))
    μIso X Y := P.isoMk (μIso (act C g) X.obj Y.obj)
    μIso_hom_natural_left f X := P.hom_ext (μ_natural_left (act C g) f.hom X.obj)
    μIso_hom_natural_right X f := P.hom_ext (μ_natural_right (act C g) X.obj f.hom)
    associativity X Y Z := P.hom_ext (associativity (act C g) X.obj Y.obj Z.obj)
    left_unitality X := P.hom_ext (left_unitality (act C g) X.obj)
    right_unitality X := P.hom_ext (right_unitality (act C g) X.obj) }

/-- The product and unit comparisons remain monoidal. -/
@[instance_reducible] def monoidalAction :
    letI := h.action
    MonoidalGroupAction G D := by
  letI := h.action
  letI := h.monoidal
  exact {
    monoidal := h.monoidal
    one_monoidal := {
      unit := P.hom_ext (NatTrans.IsMonoidal.unit (τ := (oneIso G C).hom))
      tensor X Y := P.hom_ext (NatTrans.IsMonoidal.tensor (τ := (oneIso G C).hom) X.obj Y.obj) }
    mul_monoidal g a := {
      unit := P.hom_ext (NatTrans.IsMonoidal.unit (τ := (mulIso C g a).hom))
      tensor X Y := P.hom_ext (NatTrans.IsMonoidal.tensor (τ := (mulIso C g a).hom) X.obj Y.obj) } }

end

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [TensorGroupAction k G C]

@[instance_reducible] def tensorAction :
    letI := h.action
    TensorGroupAction k G D := by
  letI := h.action
  exact { h.monoidalAction with
    linear g := ⟨fun f a => P.hom_ext ((act C g).map_smul a f.hom)⟩ }

end TranslationStable

namespace CrossedBraiding
variable {k : Type*} [Field k] [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]
    [TensorGroupAction k G C] {γ : FusionGrading k C G} (B : CrossedBraiding γ)
    {P : ObjectProperty C} [P.IsMonoidal] (h : TranslationStable G P)
    [AdmitsFusion k P.FullSubcategory] [RigidCategory P.FullSubcategory]
    [Fintype (SimpleClass P.FullSubcategory)]
local notation "D" => P.FullSubcategory
local instance : FusionCategory k D := AdmitsFusion.withDuals k D

/-- Restrict a crossed braiding along the inclusion of a stable full
tensor subcategory whose grading is induced from the ambient category. -/
def restrict (δ : FusionGrading k D G)
    (support : ∀ g (X : D), δ.component k D g X ↔ γ.component k C g X.obj) :
    letI := h.action
    letI := h.tensorAction k
    CrossedBraiding δ := by
  letI := h.action
  letI := h.tensorAction k
  refine {
    translate := fun a _ _ hx => (support _ _).mpr (B.translate a ((support _ _).mp hx))
    cross := fun {_ _} hx Y => P.isoMk (B.cross ((support _ _).mp hx) Y.obj)
    naturality_left := fun hx hx' f Y => P.hom_ext
      (B.naturality_left ((support _ _).mp hx) ((support _ _).mp hx') f.hom Y.obj)
    naturality_right := fun hx f => P.hom_ext (B.naturality_right ((support _ _).mp hx) f.hom)
    equivariance := ?_
    hexagon_forward := fun hx Y Z => P.hom_ext (B.hexagon_forward ((support _ _).mp hx) Y.obj Z.obj)
    hexagon_reverse := fun hx hy Z => P.hom_ext
      (B.hexagon_reverse ((support _ _).mp hx) ((support _ _).mp hy) Z.obj)
    unit_right := fun hx => P.hom_ext (B.unit_right ((support _ _).mp hx))
    unit_left := fun Y => P.hom_ext (B.unit_left Y.obj) }
  intro a g X hx Y
  apply P.hom_ext
  have e := B.equivariance a ((support _ _).mp hx) Y.obj
  rw [← h.conjugation a g Y] at e
  exact e

end CrossedBraiding
end CatLib
