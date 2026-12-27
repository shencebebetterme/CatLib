/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:53:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCrossing
public import CatLib.TensorCategory.Module.BimoduleEndofunctor

/-! # The relative center of an action on pairs

The monoidal equivalence with bimodule endofunctors preserves the
underlying functors and transformations. Endofunctors on the relative
center side are multiplied in functional composition order.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open RelativeHalfBraiding
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3600
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
local notation "L" => curriedActionMop C M
local notation "R" => curriedActionMop Dᴹᵒᵖ M

theorem RelativeHalfBraiding.comm_iff_module {H K : M ⥤ M} (a : RelativeHalfBraiding (L) (mop H))
    (b : RelativeHalfBraiding (L) (mop K)) (f : H ⟶ K) :
    (∀ X, f.mop ▷ (L).obj X ≫ (b.β X).hom = (a.β X).hom ≫ (L).obj X ◁ f.mop) ↔
    (∀ X m, (a.actionIso X m).inv ≫ f.app (X ⊙ₗ m) = X ⊴ₗ f.app m ≫ (b.actionIso X m).inv) := by
  refine forall_congr' fun X => ?_
  conv_lhs => rw [← cancel_epi (a.β X).inv, Iso.inv_hom_id_assoc,
    ← Category.assoc, eq_comm, ← Iso.comp_inv_eq, eq_comm]
  exact ⟨fun h m => congrArg (fun t => t.unmop.app m) h,
    fun h => Quiver.Hom.unmop_inj (NatTrans.ext (funext h))⟩

namespace BimoduleCategory
variable [MonoidalRightAction D M] [BimoduleCategory C D M]
local notation "B" => BimoduleFunctor C D M M
variable {F : C × Dᴹᵒᵖ ⥤ (M ⥤ M)ᴹᵒᵖ} [F.Monoidal] (p : PairInterchange.Presentation (pairInterchange C D M) F)

/-- Underlying both lineators is the same endofunctor. -/
def splitObj (a : RelativeCenter F) : B := toBimodule (p.split a.2)

theorem split_comm {a b : RelativeCenter F} (f : a.1.unmop ⟶ b.1.unmop) :
    (∀ U, f.mop ▷ F.obj U ≫ (b.2.β U).hom = (a.2.β U).hom ≫ F.obj U ◁ f.mop) ↔
      (let A : B := splitObj p a
       let B' : B := splitObj p b
       IsModuleNatTrans C (show A.toFunctor ⟶ B'.toFunctor from f) ∧
       IsModuleNatTrans Dᴹᵒᵖ (show A.toFunctor ⟶ B'.toFunctor from f)) := by
  rw [p.comm_iff]
  exact and_congr ((p.split a.2).left.comm_iff_module (p.split b.2).left f)
    ((p.split a.2).right.comm_iff_module (p.split b.2).right f)

/-- Restriction to the two actions on the underlying endofunctor. -/
def split : RelativeCenter F ⥤ (B)ᴹᵒᵖ where
  obj a := mop (splitObj p a)
  map {a b} f := by
    have e := (split_comm p (a := a) (b := b) f.f.unmop).mp f.comm
    exact Quiver.Hom.mop (BimoduleFunctor.Hom.mk f.f.unmop e.1 e.2)

instance : (split p).Faithful where
  map_injective h := RelativeCenter.Hom.ext (Quiver.Hom.unmop_inj
    (congrArg (fun t => t.unmop.hom) h))

instance : (split p).Full where
  map_surjective {a b} f :=
    ⟨⟨f.unmop.hom.mop, (split_comm p (a := a) (b := b) f.unmop.hom).mpr
        ⟨f.unmop.left, f.unmop.right⟩⟩, rfl⟩

/-- The joint crossing of a bimodule endofunctor in the specified coordinates. -/
def merge (U : B) : RelativeCenter F := ⟨mop U.toFunctor, p.merge (ofBimodule U)⟩

def splitMerge (U : B) : splitObj p (merge p U) ≅ U := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    change (((p.split (p.merge (ofBimodule U))).l X).inv.unmop.app m) ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 _ ≫ μₗ U.toFunctor X m
    rw [p.split_merge, Category.comp_id, actionHomRight_id, Category.id_comp]
    unfold ofBimodule
    rw [PairInterchange.Crossing.ofFactors_left]
    rfl
  · intro Y m
    change (((p.split (p.merge (ofBimodule U))).r Y).inv.unmop.app m) ≫ 𝟙 _ =
      Y ⊴ₗ 𝟙 _ ≫ μₗ U.toFunctor Y m
    rw [p.split_merge, Category.comp_id, actionHomRight_id, Category.id_comp]
    unfold ofBimodule
    rw [PairInterchange.Crossing.ofFactors_right]
    rfl

instance : (split p).IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := ⟨fun U => ⟨merge p U.unmop, ⟨(splitMerge p U.unmop).mop⟩⟩⟩

def splitUnit : 𝟙_ ((B)ᴹᵒᵖ) ≅ (split p).obj (𝟙_ (RelativeCenter F)) := by
  refine (BimoduleFunctor.isoMk (F := 𝟙_ B) (G := splitObj p (𝟙_ _)) (Iso.refl _) ?_ ?_).mop
  · intro X m
    change 𝟙 _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ ((p.split (𝟙_ (RelativeCenter F)).2).l X).inv.unmop.app m
    rw [p.left_unit, actionHomRight_id, Category.id_comp]
    change 𝟙 (X ⊙ₗ m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; simp
  · intro Y m
    change 𝟙 _ ≫ 𝟙 _ = Y ⊴ₗ 𝟙 _ ≫ ((p.split (𝟙_ (RelativeCenter F)).2).r Y).inv.unmop.app m
    rw [p.right_unit, actionHomRight_id, Category.id_comp]
    change 𝟙 (Y ⊙ₗ m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _; simp

def splitTensor (a b : RelativeCenter F) :
    (split p).obj a ⊗ (split p).obj b ≅ (split p).obj (a ⊗ b) := by
  refine (BimoduleFunctor.isoMk (F := splitObj p b ⊗ splitObj p a) (G := splitObj p (a ⊗ b)) (Iso.refl _) ?_ ?_).mop
  · intro X m
    change (((p.split a.2).l X).inv.unmop.app (b.1.unmop.obj m) ≫
      a.1.unmop.map (((p.split b.2).l X).inv.unmop.app m)) ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 _ ≫ ((p.split (a.2.tensor b.2)).l X).inv.unmop.app m
    rw [p.left_tensor, actionHomRight_id, Category.id_comp]
    change (_ ≫ _) ≫ 𝟙 _ = (((𝟙 _ ≫ _) ≫ 𝟙 _) ≫ _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  · intro Y m
    change (((p.split a.2).r Y).inv.unmop.app (b.1.unmop.obj m) ≫
      a.1.unmop.map (((p.split b.2).r Y).inv.unmop.app m)) ≫ 𝟙 _ =
      Y ⊴ₗ 𝟙 _ ≫ ((p.split (a.2.tensor b.2)).r Y).inv.unmop.app m
    rw [p.right_tensor, actionHomRight_id, Category.id_comp]
    change (_ ≫ _) ≫ 𝟙 _ = (((𝟙 _ ≫ _) ≫ 𝟙 _) ≫ _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    rfl

instance : (split p).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := splitUnit p
  μIso := splitTensor p
  μIso_hom_natural_left := by
    intro a b f c
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change f.f.unmop.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.f.unmop.app _
    simp
  μIso_hom_natural_right := by
    intro a b c f
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change c.1.unmop.map (f.f.unmop.app m) ≫ 𝟙 _ = 𝟙 _ ≫ c.1.unmop.map (f.f.unmop.app m)
    simp
  associativity := by
    intro a b c
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ a.1.unmop.map (𝟙 _) ≫ 𝟙 _
    simp
  left_unitality := by
    intro a
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  right_unitality := by
    intro a
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 _ = a.1.unmop.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp }

end BimoduleCategory
end CatLib
