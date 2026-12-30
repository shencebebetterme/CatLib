/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:10:25 +08:00
-/
module

public import CatLib.Classification.BraidedModels
public import CatLib.FusionCategory.Grothendieck.RealizationResize
public import CatLib.TensorCategory.Ribbon.Pullback
import CatLib.CategoryTheory.Linear.BraidedGenerators

/-! # Changing universes in a family of braided models

Transport the displayed braiding and ribbon structure with the marked
tensor equivalence. Both object and morphism universes can be chosen
independently above the universe of the scalar field. A complete,
separated list of braided models remains complete and separated.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 780000
universe u v w u' v'
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
    {unit dual} {h : t.Laws unit dual}

namespace BraidedRealization
variable (P : BraidedRealization k h)

theorem exists_resize :
    ∃ (Q : BraidedRealization.{max u w,max v w,w} k h) (E : LinearBraidedEquivalence k Q.C P.C),
      ∀ i, SimpleClass.equivOfEquivalence E.equiv (Q.labels i) = P.labels i := by
  obtain ⟨Q,e,l,⟨m⟩,labels⟩ := Realization.exists_resize.{u,v} P.toRealization
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let b := BraidedCategory.ofFullyFaithful e.functor
  let : e.functor.Braided := TensorGenerators.pullBraided e.functor
  exact ⟨BraidedRealization.mk Q (braiding := b),⟨e⟩,labels⟩

/-- The transported braiding, with all simple labels retained. -/
def resize : BraidedRealization.{max u w,max v w,w} k h := (exists_resize.{u,v} P).choose

def resizeEquivalence : LinearBraidedEquivalence k (resize.{u,v} P).C P.C :=
  (exists_resize.{u,v} P).choose_spec.choose

theorem resize_labels (i : Fin n) :
    SimpleClass.equivOfEquivalence (resizeEquivalence.{u,v} P).equiv
      ((resize.{u,v} P).labels i) = P.labels i :=
  (exists_resize.{u,v} P).choose_spec.choose_spec i

end BraidedRealization

namespace RibbonRealization
variable (P : RibbonRealization k h)

/-- Pull the ribbon structure back by the very same labelled equivalence. -/
def resize : RibbonRealization.{max u w,max v w,w} k h :=
  ⟨BraidedRealization.resize.{u,v} P.toBraidedRealization,
    P.ribbon.pullback (BraidedRealization.resizeEquivalence.{u,v} P.toBraidedRealization).equiv.functor⟩

theorem resize_twist (X : (resize.{u,v} P).C) :
    let E := BraidedRealization.resizeEquivalence.{u,v} P.toBraidedRealization
    E.equiv.functor.map ((resize.{u,v} P).ribbon.θ.hom.app X) =
      P.ribbon.θ.hom.app (E.equiv.functor.obj X) :=
  P.ribbon.map_pullback _ X

end RibbonRealization

/-- Reuse a family of representatives in the new universes. -/
theorem BraidedModels.resize {I : Type*}
    {P : I → RibbonRealization.{max u' w,max v' w,w} k h} (M : BraidedModels P) :
    BraidedModels (fun i => RibbonRealization.resize.{u,v} (P i)) where
  cover Q := by
    obtain ⟨i,⟨e⟩⟩ := M.cover (BraidedRealization.resize.{u',v'} Q)
    exact ⟨i,⟨((BraidedRealization.resizeEquivalence.{u',v'} Q).symm.trans e).trans
      (BraidedRealization.resizeEquivalence.{u,v} (P i).toBraidedRealization).symm⟩⟩
  separate i j := by
    rintro ⟨e⟩
    exact M.separate i j ⟨((BraidedRealization.resizeEquivalence.{u,v}
      (P i).toBraidedRealization).symm.trans e).trans
      (BraidedRealization.resizeEquivalence.{u,v} (P j).toBraidedRealization)⟩

end CatLib.FusionTable
