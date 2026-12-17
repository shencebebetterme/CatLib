/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:09:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.EnvelopingLineator
public import CatLib.TensorCategory.Module.RegularBimoduleCenterLinear

/-! # From the enveloping action to commuting actions

The restriction of a module endofunctor has an intertwining square for
each exterior pair. This is equivalent to the two individual squares.
Composition gives the monoidal comparison on the dual category.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false


namespace RegularEnvelopingAction
open SandwichLineator

variable {C E : Type*} [Category* C] [MonoidalCategory C]
    [Category* E] [MonoidalCategory E] {J : C × Cᴹᵒᵖ ⥤ E} [J.Monoidal]
    [MonoidalLeftAction E C] (r : RegularEnvelopingAction J)
    {U V : ModuleFunctor E C C}

/-- Restrict the simultaneous action of `C ⊠ C^rev` along the two factors. -/
abbrev split (U : ModuleFunctor E C C) := (r.restrict U).bimodule

theorem comm_iff (f : U.toFunctor ⟶ V.toFunctor) (P : C × Cᴹᵒᵖ) (m : C) :
    (μₗ U.toFunctor (J.obj P) m ≫ f.app (J.obj P ⊙ₗ m) =
      J.obj P ⊴ₗ f.app m ≫ μₗ V.toFunctor (J.obj P) m) ↔
    (((r.restrict U).iso P m).hom ≫ f.app (sandwich P m) =
      (P.1 ◁ f.app m) ▷ P.2.unmop ≫ ((r.restrict V).iso P m).hom) := by
  rw [← cancel_mono (V.toFunctor.map (r.iso P m).hom), Category.assoc, ← f.naturality,
    r.restrict_comm_assoc, Category.assoc, r.restrict_comm, reassoc_of% r.natural_obj, cancel_epi]

theorem split_comm (f : U ⟶ V) (P : C × Cᴹᵒᵖ) (L : C ⥤ C)
    (a : ∀ m, sandwich P m ≅ L.obj m)
    (nat : ∀ {m n} (g : m ⟶ n),
      (P.1 ◁ g) ▷ P.2.unmop ≫ (a n).hom = (a m).hom ≫ L.map g) (m : C) :
    ((r.restrict U).adapt P a m).hom ≫ f.hom.app (L.obj m) =
      L.map (f.hom.app m) ≫ ((r.restrict V).adapt P a m).hom := by
  have eq := (r.comm_iff (U := U) (V := V) f.hom P m).mp (f.comm _ _)
  apply (cancel_epi (a _).hom).mp
  rw [adapt_comm_assoc, f.hom.naturality, reassoc_of% eq, ← reassoc_of% nat, adapt_comm]

/-- A module transformation restricts to a bimodule transformation. -/
def splitMap (f : U ⟶ V) : r.split U ⟶ r.split V where
  hom := f.hom
  left := fun X m => r.split_comm f (lPair X) (tensorLeft X) (lIso X) (l_nat X) m
  right := fun Y m => r.split_comm f (rPair Y.unmop) (tensorRight Y.unmop)
    (rIso Y.unmop) (r_nat Y.unmop) m

/-- Conversely, a bimodule transformation commutes with every pure action. -/
theorem comm_of_split (f : r.split U ⟶ r.split V) (P : C × Cᴹᵒᵖ) (m : C) :
    μₗ U.toFunctor (J.obj P) m ≫ f.hom.app (J.obj P ⊙ₗ m) =
      J.obj P ⊴ₗ f.hom.app m ≫ μₗ V.toFunctor (J.obj P) m := by
  rw [r.comm_iff (U := U) (V := V)]
  obtain ⟨X, ⟨Y⟩⟩ := P
  have hl : ((r.restrict U).l X m).hom ≫ f.hom.app (X ⊗ m) =
      X ◁ f.hom.app m ≫ ((r.restrict V).l X m).hom := f.left X m
  have hr : ((r.restrict U).r Y (X ⊗ m)).hom ≫ f.hom.app ((X ⊗ m) ⊗ Y) =
      f.hom.app (X ⊗ m) ▷ Y ≫ ((r.restrict V).r Y (X ⊗ m)).hom := f.right (mop Y) _
  rw [right_left, right_left, Category.assoc]
  unfold sandwich
  dsimp
  rw [hr, ← comp_whiskerRight_assoc, hl, comp_whiskerRight, Category.assoc]

/-- Restriction acts as the identity on the underlying transformations. -/
def splitFunctor : ModuleFunctor E C C ⥤ BimoduleFunctor C C C C where
  obj := r.split
  map := r.splitMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : r.splitFunctor.Faithful where
  map_injective h := ModuleFunctor.Hom.ext (congrArg BimoduleFunctor.Hom.hom h)

theorem split_id (P : C × Cᴹᵒᵖ) {L : C → C} (a : ∀ m, sandwich P m ≅ L m) (m : C) :
    ((r.restrict (ModuleFunctor.id E C)).adapt P a m).hom = 𝟙 (L m) := by
  change (a m).inv ≫ ((r.iso P m).inv ≫ 𝟙 _ ≫ (r.iso P m).hom) ≫ (a m).hom = _
  simp

theorem split_comp (U V : ModuleFunctor E C C) (P : C × Cᴹᵒᵖ) {L : C → C}
    (a : ∀ m, sandwich P m ≅ L m) (m : C) :
    ((r.restrict (U.comp V)).adapt P a m).hom =
      ((r.restrict V).adapt P a (U.toFunctor.obj m)).hom ≫
        V.toFunctor.map ((r.restrict U).adapt P a m).hom := by
  simp only [adapt, restrict, μₗIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change (a _).inv ≫ ((r.iso P _).inv ≫
    (μₗ V.toFunctor _ _ ≫ V.toFunctor.map (μₗ U.toFunctor _ _)) ≫
    V.toFunctor.map (U.toFunctor.map (r.iso P _).hom)) ≫
    V.toFunctor.map (U.toFunctor.map (a _).hom) = _
  simp

/-- The identity functor carries the identity lineators after restriction. -/
def splitUnit : 𝟙_ (BimoduleFunctor C C C C) ≅ r.splitFunctor.obj (𝟙_ (ModuleFunctor E C C)) := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    change 𝟙 _ ≫ 𝟙 _ = X ◁ 𝟙 _ ≫ ((r.restrict (ModuleFunctor.id E C)).l X m).hom
    simp [l, r.split_id]
    rfl
  · intro Y m
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ▷ Y.unmop ≫ ((r.restrict (ModuleFunctor.id E C)).r Y.unmop m).hom
    simp [SandwichLineator.r, r.split_id]
    rfl

/-- The composite has the same two lineators whether one restricts
before or after composition. -/
def splitTensor (U V : ModuleFunctor E C C) :
    r.splitFunctor.obj U ⊗ r.splitFunctor.obj V ≅ r.splitFunctor.obj (U ⊗ V) := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    change (((r.restrict V).l X (U.toFunctor.obj m)).hom ≫
      V.toFunctor.map ((r.restrict U).l X m).hom) ≫ 𝟙 _ =
      X ◁ 𝟙 _ ≫ ((r.restrict (U.comp V)).l X m).hom
    simp only [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (r.split_comp U V (lPair X) (L := fun m => X ⊗ m) (lIso X) m).symm
  · intro Y m
    change (((r.restrict V).r Y.unmop (U.toFunctor.obj m)).hom ≫
      V.toFunctor.map ((r.restrict U).r Y.unmop m).hom) ≫ 𝟙 _ =
      𝟙 _ ▷ Y.unmop ≫ ((r.restrict (U.comp V)).r Y.unmop m).hom
    simp only [Category.comp_id, id_whiskerRight, Category.id_comp]
    exact (r.split_comp U V (rPair Y.unmop) (L := fun m => m ⊗ Y.unmop) (rIso Y.unmop) m).symm

instance : r.splitFunctor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := r.splitUnit
  μIso := r.splitTensor
  μIso_hom_natural_left := by
    intro U V f W
    apply BimoduleFunctor.Hom.ext
    ext m
    change W.toFunctor.map (f.hom.app m) ≫ 𝟙 _ = 𝟙 _ ≫ W.toFunctor.map (f.hom.app m)
    simp
  μIso_hom_natural_right := by
    intro V W U f
    apply BimoduleFunctor.Hom.ext
    ext m
    change f.hom.app (U.toFunctor.obj m) ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app (U.toFunctor.obj m)
    simp
  associativity := by
    intro U V W
    apply BimoduleFunctor.Hom.ext
    ext m
    change W.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := by
    intro U
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 _ = U.toFunctor.map (𝟙 m) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  right_unitality := by
    intro U
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 (U.toFunctor.obj m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp }

end RegularEnvelopingAction
end CatLib.InternalHochschild
