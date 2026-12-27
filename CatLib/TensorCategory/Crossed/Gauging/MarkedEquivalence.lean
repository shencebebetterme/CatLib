/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:09:32 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Marked
public import CatLib.TensorCategory.BraidedAutoequivalence
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Inverting an equivalence over Rep(G)

The unit gives an explicit comparison on the inverse functor. Its
compatibility with the counit follows from the triangle identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

universe v w u
variable {k G : Type u} [Field k] [Group G] {X Y : Marked.{v,w} k G}
    (F : X ⟶ Y) [F.toFunctor.IsEquivalence]

local notation "E" => F.toFunctor.asEquivalence

/-- Inverse arrow over the representation category. -/
def inverse : Y ⟶ X := by
  let : (E).functor.Braided := F.braided
  let : (E).functor.Linear k := F.linear
  let : (E).functor.Additive := F.additive
  let := (E).inverseMonoidal
  let := inverseBraided E
  let : (E).unitIso.hom.IsMonoidal := inferInstanceAs (E).unit.IsMonoidal
  refine { toFunctor := (E).inverse
           square := X.inclusion.rightUnitor.symm ≪≫
             Functor.isoWhiskerLeft X.inclusion (E).unitIso ≪≫
             (Functor.associator X.inclusion F.toFunctor (E).inverse).symm ≪≫
             Functor.isoWhiskerRight F.square.symm (E).inverse
           monoidal := ?_ }
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

@[simp] theorem inverse_square (V : FDRep k G) :
    (inverse F).square.hom.app V =
      (E).unit.app (X.inclusion.obj V) ≫ (E).inverse.map (F.square.inv.app V) := by
  simp [inverse]

/-- The underlying tensor equivalence and its inverse are a bicategorical equivalence. -/
def toEquivalence : Bicategory.Equivalence X Y := by
  let : (E).functor.Braided := F.braided
  let := (E).inverseMonoidal
  refine Bicategory.Equivalence.mkOfAdjointifyCounit (f := F) (g := inverse F)
    (isoMk (E).unitIso (inferInstanceAs (E).unit.IsMonoidal) ?_)
    (isoMk (E).counitIso (inferInstanceAs (E).counit.IsMonoidal) ?_)
  · intro V
    erw [Hom.comp_square, inverse_square, Category.assoc, ← (E).inverse.map_comp,
      Iso.inv_hom_id_app, (E).inverse.map_id, Category.comp_id]
    exact Category.id_comp _
  · intro V
    erw [Hom.comp_square, inverse_square, (E).functor.map_comp, Category.assoc, Category.assoc,
      (E).counit_naturality, ← Category.assoc ((E).functor.map _), (E).functor_unit_comp,
      Category.id_comp, Iso.hom_inv_id_app]
    rfl

@[simp] theorem toEquivalence_hom : (toEquivalence F).hom = F := rfl

end CatLib.Gauging.Marked
