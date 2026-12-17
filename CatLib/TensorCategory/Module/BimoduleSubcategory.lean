/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:14:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleBaseChange
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Bimodules in a full monoidal subcategory

For algebras in a full monoidal subcategory, a bimodule in the ambient
category comes from the subcategory precisely when its carrier does.
When inclusion preserves coequalizers, this comparison respects balanced
tensor products. This identifies the neutral block in EGNO Lemma 9.8.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Change of base along a fully faithful tensor functor is fully faithful. -/
def mapFullyFaithful {D : Type*} [Category* D] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] (ff : F.FullyFaithful) (A B : Mon C) :
    (map F A B).FullyFaithful where
  preimage {M N} f := {
    hom := ff.preimage f.hom
    left_act_hom := by
      apply ff.map_injective
      apply (cancel_epi (μ F A.X M.X)).mp
      rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ← μ_natural_right_assoc,
        ff.map_preimage, ← Category.assoc]
      exact f.left_act_hom
    right_act_hom := by
      apply ff.map_injective
      apply (cancel_epi (μ F M.X B.X)).mp
      rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ← μ_natural_left_assoc,
        ff.map_preimage, ← Category.assoc]
      exact f.right_act_hom }
  map_preimage f := Bimod.hom_ext _ _ (ff.map_preimage f.hom)
  preimage_map f := Bimod.hom_ext _ _ (ff.preimage_map f.hom)

variable (P : ObjectProperty C) [P.IsMonoidal] (A B : Mon P.FullSubcategory)
local notation "A'" => P.ι.mapMon.obj A
local notation "B'" => P.ι.mapMon.obj B

/-- Lift both actions through the full inclusion, retaining the carrier. -/
def restrict (M : Bimod (A') (B')) (h : P M.X) : Bimod A B where
  X := ⟨M.X,h⟩
  actLeft := ObjectProperty.homMk M.actLeft
  actRight := ObjectProperty.homMk M.actRight
  one_actLeft := by
    apply P.hom_ext
    have e := M.one_actLeft
    change (ε P.ι ≫ P.ι.map (MonObj.one (X := A.X))) ▷ M.X ≫ _ = _ at e
    rw [ObjectProperty.ι_ε, Category.id_comp] at e
    exact e
  actRight_one := by
    apply P.hom_ext
    have e := M.actRight_one
    change M.X ◁ (ε P.ι ≫ P.ι.map (MonObj.one (X := B.X))) ≫ _ = _ at e
    rw [ObjectProperty.ι_ε, Category.id_comp] at e
    exact e
  left_assoc := by
    apply P.hom_ext
    have e := M.left_assoc
    change (μ P.ι A.X A.X ≫ P.ι.map (MonObj.mul (X := A.X))) ▷ M.X ≫ _ = _ at e
    rw [ObjectProperty.ι_μ, Category.id_comp] at e
    exact e
  right_assoc := by
    apply P.hom_ext
    have e := M.right_assoc
    change M.X ◁ (μ P.ι B.X B.X ≫ P.ι.map (MonObj.mul (X := B.X))) ≫ _ = _ at e
    rw [ObjectProperty.ι_μ, Category.id_comp] at e
    exact e
  middle_assoc := P.hom_ext M.middle_assoc

/-- Extending back to the ambient category recovers the given bimodule. -/
def mapRestrictIso (M : Bimod (A') (B')) (h : P M.X) :
    (map P.ι A B).obj (restrict P A B M h) ≅ M :=
  Bimod.isoOfIso (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact Category.id_comp M.actLeft) (by
    simp only [Iso.refl_hom, Category.comp_id, id_whiskerRight, Category.id_comp]
    exact Category.id_comp M.actRight)

variable (Q : ObjectProperty (Bimod (P.ι.mapMon.obj A) (P.ι.mapMon.obj B)))

/-- The bimodule category of the subcategory is equivalent to the full
subcategory cut out by the same property of the carrier. -/
def subcategoryEquivalence (h : ∀ M, Q M ↔ P M.X) : Bimod A B ≌ Q.FullSubcategory :=
  letI := (mapFullyFaithful P.fullyFaithfulι A B).full
  letI := (mapFullyFaithful P.fullyFaithfulι A B).faithful
  letI F := Q.lift (map P.ι A B) (fun M : Bimod A B => (h ((map P.ι A B).obj M)).mpr M.X.property)
  letI : F.EssSurj := ⟨fun M =>
    ⟨restrict P A B M.obj ((h _).mp M.property), ⟨Q.isoMk (mapRestrictIso P A B M.obj ((h _).mp M.property))⟩⟩⟩
  letI : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  F.asEquivalence

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers P.FullSubcategory]
  [∀ X : P.FullSubcategory, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : P.FullSubcategory, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair P.ι]

/-- The equivalence respects the relative tensor product of endobimodules. -/
instance subcategoryEquivalenceMonoidal
    (R : ObjectProperty (Bimod (A') (A'))) [R.IsMonoidal] (hr : ∀ M, R M ↔ P M.X) :
    (subcategoryEquivalence P A A R hr).functor.Monoidal :=
  monoidalLift R (map P.ι A A) (fun M : Bimod A A => (hr ((map P.ι A A).obj M)).mpr M.X.property)

end CatLib.Bimodule
