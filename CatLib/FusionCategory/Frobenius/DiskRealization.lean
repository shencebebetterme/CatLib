/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:06:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskActions
public import CatLib.FusionCategory.Frobenius.DiskConjugation

/-! # Realization of all the internal motions of a four-disk system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096


variable {K : Type} {n m l j : ℕ}

/-- The union of motions coming from two disjoint subdisks. -/
def beside (U : Set (GroupOn n)) (b : Fin m → K) : Set (GroupOn (n+m)) :=
  (front n m) '' U ∪ (back n m) '' (stabilizer b : Set _)

/-- Internal motions in the standard ordering of four disks. -/
def inside (a : Fin n → K) (b : Fin m → K) (d : Fin l → K) (e : Fin j → K) :=
  beside (beside (beside (stabilizer a : Set (GroupOn n)) b) d) e

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype K] (X : K → C)

/-- The given subset of the braid group realizes each motion on the system. -/
def Realizes (a : Fin n → K) (D : System C) (i : D.source ≅ word X a)
    (U : Set (GroupOn n)) : Prop :=
  ∀ s ∈ D.motions, ∃ g : stabilizer a, g.val ∈ U ∧
    i.hom ≫ coloredMove X a g = s ≫ i.hom

theorem realizes_one (a : Fin n → K) :
    Realizes X a (single X a) (Iso.refl _) (stabilizer a : Set (GroupOn n)) := by
  rintro _ ⟨g,rfl⟩
  exact ⟨g,g.property,(Category.id_comp _).trans (Category.comp_id _).symm⟩

theorem realizes_more {a : Fin n → K} {D : System C} {i : D.source ≅ word X a}
    {U : Set (GroupOn n)} (h : Realizes X a D i U) (b : Fin m → K) :
    Realizes X (concat a b) (D.tensor (single X b))
      (whiskerRightIso i (word X b) ≪≫ concatIso X a b) (beside U b) := by
  rintro _ (⟨s,hs,rfl⟩|⟨_,⟨g,rfl⟩,rfl⟩)
  · obtain ⟨g,hg,he⟩ := h s hs
    have hv : front n m g.val ∈ stabilizer (concat a b) :=
      (match_front a b g.val).trans (congrArg (fun t => concat t b) g.property)
    refine ⟨⟨_,hv⟩,Or.inl ⟨_,hg,rfl⟩,?_⟩
    change (i.hom ▷ word X b ≫ (concatIso X a b).hom) ≫ _ =
      s ▷ word X b ≫ i.hom ▷ word X b ≫ (concatIso X a b).hom
    rw [coloredMove_eq_block] at he ⊢
    rw [Category.assoc,front_action,← Category.assoc,← comp_whiskerRight,he,
      comp_whiskerRight,Category.assoc]
  · have hv : back n m g.val ∈ stabilizer (concat a b) :=
      (match_back a b g.val).trans (congrArg (concat a) g.property)
    refine ⟨⟨_,hv⟩,Or.inr ⟨_,g.property,rfl⟩,?_⟩
    change (i.hom ▷ word X b ≫ (concatIso X a b).hom) ≫ _ =
      D.source ◁ coloredMove X b g ≫ i.hom ▷ word X b ≫ (concatIso X a b).hom
    rw [coloredMove_eq_block,coloredMove_eq_block]
    rw [Category.assoc,back_action X a g.val g.property,whisker_exchange_assoc]

theorem realizes_four (a : Fin n → K) (b : Fin m → K) (d : Fin l → K) (e : Fin j → K) :
    Realizes X (joined a b d e) (fourSystem X a b d e) (fourIso a b d e X)
      (inside a b d e) := by
  have h := realizes_more X (realizes_one X a) b
  have hr : whiskerRightIso (Iso.refl (word X a)) (word X b) ≪≫ concatIso X a b =
      concatIso X a b := by ext; simp
  erw [hr] at h
  exact realizes_more X (realizes_more X h d) e

end CatLib.Frobenius.Disk
