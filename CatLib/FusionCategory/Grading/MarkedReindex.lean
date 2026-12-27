/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:43:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Reindex
public import CatLib.FusionCategory.Grading.MarkedModel

@[expose] public section

/-! # Relabelling marked extensions

Changing the group preserves the marking and acts on graded
equivalences without changing the underlying monoidal functor.
The two groups may live in unrelated universes.
-/

noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {G H : Type*} [Group G] [Group H]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

def GradedEquivalence.reindex {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [FusionCategory k D] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    {γ : FusionGrading k C G} {δ : FusionGrading k D G}
    (a : γ.GradedEquivalence δ) (e : H ≃* G) :
    (γ.reindex e).GradedEquivalence (δ.reindex e) where
  equiv := a.equiv
  additive := a.additive
  linear := a.linear
  monoidal := a.monoidal
  preserves h X p := (δ.reindex_component e _ _).mpr
    (a.preserves (e h) X ((γ.reindex_component e _ _).mp p))

def Model.reindex (X : Model k G) (e : H ≃* G) : Model k H where
  category := X.category
  simples := X.simples
  grading := X.grading.reindex e
  faithful := (X.grading.reindex_faithful_iff e).mpr X.faithful

namespace MarkedModel
variable (X Y : MarkedModel k G B) (e : H ≃* G)

/-- Keep the same functor identifying the neutral component. -/
def reindex : MarkedModel k H B where
  model := X.model.reindex e
  marking := {
    functor := X.marking.functor
    additive := X.marking.additive
    linear := X.marking.linear
    monoidal := X.marking.monoidal
    full := X.marking.full
    faithful := X.marking.faithful
    image Y := by
      change _ ↔ (X.model.grading.reindex e).component k _ 1 Y
      rw [reindex_component,map_one]
      exact X.marking.image Y }

theorem reindex_classOf (h : X.classOf = Y.classOf) :
    (X.reindex e).classOf = (Y.reindex e).classOf := by
  obtain ⟨a,i,t⟩ := (classOf_eq_iff X Y).mp h
  exact (classOf_eq_iff _ _).mpr ⟨a.reindex e,i,t⟩

theorem reindex_symm_classOf :
    ((X.reindex e).reindex e.symm).classOf = X.classOf := by
  let a : ((X.model.grading.reindex e).reindex e.symm).GradedEquivalence X.model.grading :=
    { equiv := CategoryTheory.Equivalence.refl
      additive := inferInstanceAs (𝟭 X.model.category.carrier).Additive
      linear := inferInstanceAs ((𝟭 X.model.category.carrier).Linear k)
      monoidal := inferInstanceAs (𝟭 X.model.category.carrier).Monoidal
      preserves g Y h := by rw [reindex_symm] at h; exact h }
  exact Quotient.sound ⟨a,MonoidallyIsomorphic.rightUnitor X.marking.functor⟩

variable (k B) in
/-- Relabelling the degrees induces an equivalence of the corresponding
classes of marked fusion categories. -/
def reindexEquiv : Classes k G B ≃ Classes k H B where
  toFun := Quotient.lift (fun X => (X.reindex e).classOf)
    (fun X Y h => X.reindex_classOf Y e (Quotient.sound h))
  invFun := Quotient.lift (fun X => (X.reindex e.symm).classOf)
    (fun X Y h => X.reindex_classOf Y e.symm (Quotient.sound h))
  left_inv x := Quotient.inductionOn x fun M => M.reindex_symm_classOf e
  right_inv x := Quotient.inductionOn x fun M => M.reindex_symm_classOf e.symm

@[simp] theorem reindexEquiv_apply :
    reindexEquiv k B e X.classOf = (X.reindex e).classOf := rfl

@[simp] theorem reindex_classOf_iff :
    (X.reindex e).classOf = (Y.reindex e).classOf ↔ X.classOf = Y.classOf :=
  ⟨fun h => (reindexEquiv k B e).injective h, X.reindex_classOf Y e⟩
end MarkedModel
end CatLib.FusionGrading
