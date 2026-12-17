/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:25:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Panel

/-! # Joining consecutive words in a longer list -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type} [Fintype I] (F : I → C) {n m l : ℕ}


def Regroup {u : Fin n → I} {v : Fin m → I} {X Y : C}
    (i : X ⟶ word F u) (j : Y ⟶ word F v) (t : X ⟶ Y) : Prop :=
  ∃ f, Motion F u v (fun _ => 1) f ∧ i ≫ f = t ≫ j

theorem Regroup.next {u : Fin n → I} {v : Fin m → I} {X Y : C}
    {i : X ⟶ word F u} {j : Y ⟶ word F v} {t : X ⟶ Y}
    (h : Regroup F i j t) (d : Fin l → I) :
    Regroup F (u := concat u d) (v := concat v d)
      (i ▷ word F d ≫ (concatIso F u d).hom) (j ▷ word F d ≫ (concatIso F v d).hom)
      (t ▷ word F d) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,eg⟩ := hf.extend F d
  refine ⟨_,hg,?_⟩
  rw [Category.assoc,eg,← comp_whiskerRight_assoc,he,comp_whiskerRight,Category.assoc]

theorem join_action {X : C} (u : Fin n → I) (a : Fin m → I) (b : Fin l → I)
    (i : X ⟶ word F u) :
    Regroup F (u := concat (concat u a) b) (v := concat u (concat a b))
      ((i ▷ word F a ≫ (concatIso F u a).hom) ▷ word F b ≫ (concatIso F (concat u a) b).hom)
      (i ▷ word F (concat a b) ≫ (concatIso F u (concat a b)).hom)
      ((α_ X (word F a) (word F b)).hom ≫ X ◁ (concatIso F a b).hom) := by
  obtain ⟨f,hf,eq⟩ := associate_action F u a b
  obtain ⟨g,hg,eg⟩ := hf.reverse_id
  refine ⟨g,hg,?_⟩
  rw [comp_whiskerRight,Category.assoc,Category.assoc,Category.assoc,
    whisker_exchange_assoc,← associator_naturality_left_assoc]
  have hh := congrArg (· ≫ g) eq
  simp only [Category.assoc,eg,Category.comp_id] at hh
  rw [hh,Iso.hom_inv_id_assoc]

end CatLib.Frobenius.Disk
