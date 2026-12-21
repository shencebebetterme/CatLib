/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:31:32 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Represent
public import CatLib.TensorCategory.RelativeModular.Twists
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Invertibility of the relative modular object with simple unit -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
  [MonoidalPreadditive D] [RigidCategory D] [Simple (𝟙_ D)]

/-- The triangle identity makes the cup invertible after tensoring on
the left by Y. Monicity of the untensored cup detects equality there. -/
theorem invertible_of_cap_source (X Y : D) [ExactPairing X Y] (e : Y ⊗ X ≅ 𝟙_ D) :
    IsTensorInvertible Y := by
  let := Simple.of_iso e
  have nx : 𝟙 X ≠ 0 := by
    intro h
    apply id_nonzero (Y ⊗ X)
    rw [← whiskerLeft_id,h,MonoidalPreadditive.whiskerLeft_zero]
  obtain ⟨nu,nv⟩ := exactPairing_maps_ne_zero X Y nx
  have := isIso_of_hom_simple nv
  have := mono_of_nonzero_from_simple nu
  have t : IsIso (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) := by
    rw [ExactPairing.coevaluation_evaluation]
    infer_instance
  have := IsIso.of_isIso_comp_right (Y ◁ η_ X Y) ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y)
  have : Epi (η_ X Y) := by
    constructor
    intro Z f g h
    have d : Y ◁ f = Y ◁ g := by
      apply (cancel_epi (Y ◁ η_ X Y)).mp
      rw [← whiskerLeft_comp,← whiskerLeft_comp,h]
    have w : (X ⊗ Y) ◁ f = (X ⊗ Y) ◁ g := by
      apply (cancel_mono (α_ X Y Z).hom).mp
      rw [associator_naturality_right,associator_naturality_right,d]
    let := (tensorRightAdjunction (ᘁZ) Z).isRightAdjoint
    have : Mono (η_ X Y ▷ Z) := (tensorRight Z).map_mono _
    apply (cancel_epi (λ_ (X ⊗ Y)).hom).mp
    rw [← leftUnitor_naturality,← leftUnitor_naturality,cancel_mono]
    apply (cancel_mono (η_ X Y ▷ Z)).mp
    rw [whisker_exchange,whisker_exchange,w]
  let := isIso_of_mono_of_epi (η_ X Y)
  exact ⟨X,⟨e⟩,⟨(asIso (η_ X Y)).symm⟩⟩

section
variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [RigidCategory C] [MonoidalCategory D] [RigidCategory D]
  {F : C ⥤ D} [F.Monoidal] {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I) {X : D}

include l a

/-- Shimizu, Proposition 4.7(2), without projective pairings or field assumptions. -/
theorem IsRelative.invertible (h : IsRelative L I X) : IsTensorInvertible X := by
  obtain ⟨e⟩ := h
  let j := comparisonLeft l a (further l e)
  let y := cancelLeft l a e j
  let z := cancel l a e
  let W := ((F ⋙ tensorRight (Xᘁ)).obj (𝟙_ C))ᘁ
  let d : (Wᘁ : D) ≅ (ᘁX : D) := (ρ_ _).symm ≪≫ whiskerLeftIso _ z.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso y _ ≪≫ λ_ _
  exact ⟨ᘁX,⟨z⟩,⟨whiskerRightIso d.symm X ≪≫ y⟩⟩

/-- All four natural isomorphisms in Proposition 4.6. -/
theorem four_twists (h : IsRelative L I X) :
    Nonempty (tensorRight X ⋙ L ≅ I) ∧ Nonempty (tensorLeft X ⋙ L ≅ I) ∧
    Nonempty (tensorRight (Xᘁ) ⋙ I ≅ L) ∧ Nonempty (tensorLeft (Xᘁ) ⋙ I ≅ L) :=
  let u := IsRelative.invertible l a h
  ⟨h,twistLeft l a h u,untwist h u,untwistLeft l a h u⟩


open Functor

/-- The outer adjoints in (4.5), in both tensor orders. -/
theorem outer_twists {E G : C ⥤ D} (u : E ⊣ L) (v : I ⊣ G) (h : IsRelative L I X) :
    Nonempty (F ⋙ tensorRight (Xᘁ) ≅ G) ∧ Nonempty (F ⋙ tensorLeft (ᘁX) ≅ G) ∧
    Nonempty (F ⋙ tensorRight X ≅ E) ∧ Nonempty (F ⋙ tensorLeft ((Xᘁ)ᘁ) ≅ E) := by
  obtain ⟨⟨i⟩,⟨j⟩,⟨p⟩,⟨q⟩⟩ := four_twists l a h
  exact ⟨⟨(further l i).rightAdjointUniq v⟩,
    ⟨(((tensorLeftAdjunction (ᘁX) X).comp l).ofNatIsoLeft j).rightAdjointUniq v⟩,
    ⟨((a.comp (tensorRightAdjunction X (Xᘁ))).ofNatIsoRight p).leftAdjointUniq u⟩,
    ⟨((a.comp (tensorLeftAdjunction (Xᘁ) ((Xᘁ)ᘁ))).ofNatIsoRight q).leftAdjointUniq u⟩⟩

/-- Equation (4.6). Both outer adjoints recover the same relative object. -/
theorem outer_units {E G : C ⥤ D} (u : E ⊣ L) (v : I ⊣ G) (h : IsRelative L I X) :
    Nonempty (X ≅ E.obj (𝟙_ C)) ∧ Nonempty (X ≅ ᘁ(G.obj (𝟙_ C))) ∧
      Nonempty (X ≅ (G.obj (𝟙_ C))ᘁ) ∧ Nonempty (X ≅ (Xᘁ)ᘁ) := by
  obtain ⟨_,_,⟨p⟩,⟨q⟩⟩ := outer_twists l a u v h
  let i := (atUnit (F := F) X).symm ≪≫ p.app (𝟙_ C)
  let j := (atUnitLeft (F := F) ((Xᘁ)ᘁ)).symm ≪≫ q.app (𝟙_ C)
  obtain ⟨t⟩ := recover l v h
  exact ⟨⟨i⟩,(criterion l a v X).mp h,⟨i ≪≫ j.symm ≪≫ dualIso t.symm⟩,
    ⟨i ≪≫ j.symm⟩⟩

end
end CatLib.RelativeModular
