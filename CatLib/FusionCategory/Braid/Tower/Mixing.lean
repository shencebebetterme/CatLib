/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:30:03 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Annulus

/-! # Off-diagonal blocks from two paths and the last crossing -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open ArtinBraid MonoidalPreadditive MonoidalLinear BraidedCategory
variable {i j k z x : SimpleClass C} {r : RibbonStructure C}
local notation "t" => twistScalar ℂ r
local notation "B" => Iso.hom (lastCrossing x.rep z.rep)
local notation "A" => r.θ.hom.app (z.rep ⊗ x.rep) ▷ x.rep
local notation "W" => (z.rep ⊗ x.rep) ⊗ x.rep

def TwoPaths (r : RibbonStructure C) (x z i j k : SimpleClass C) : Prop :=
  Edge x.rep z j ∧ Edge x.rep z k ∧
  (∀ l, Edge x.rep z l → Edge x.rep l i → l = j ∨ l = k) ∧
  (Excluded r x z i j ∨ Excluded r x z i k)

private theorem last_input {f : i.rep ⟶ W}
    (h : ∀ l, Edge x.rep z l → l ≠ j → ∀ p : z.rep ⊗ x.rep ⟶ l.rep,
      f ≫ p ▷ x.rep = 0) : f ≫ A = t j • f := by
  obtain ⟨V⟩ := Semisimple.AlgebraicFrame.nonempty (k:=ℂ)
    (IsMultifusionCategory.semisimple (k:=ℂ) (z.rep ⊗ x.rep))
  have eq (l : L) (p : z.rep ⊗ x.rep ⟶ l.rep) :
      (f ≫ A) ≫ p ▷ x.rep = (t j • f) ≫ p ▷ x.rep := by
    rw [assoc,← comp_whiskerRight,eigen_out,smul_whiskerRight,Linear.comp_smul,Linear.smul_comp]
    by_cases e : l = j
    · subst l; rfl
    by_cases n : p = 0
    · simp [n]
    simp [h _ (occurs_of_out n) e p]
  have split : (∑ l, V.π l ▷ x.rep ≫ V.ι l ▷ x.rep) = 𝟙 W := by
    simp only [← comp_whiskerRight,← sum_whiskerRight,V.total,id_whiskerRight]
  apply (cancel_mono (𝟙 W)).mp
  rw [← split,Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [← assoc,eq,assoc]

private theorem last_output {f : W ⟶ i.rep}
    (h : ∀ l, Edge x.rep z l → l ≠ k → ∀ p : l.rep ⟶ z.rep ⊗ x.rep,
      p ▷ x.rep ≫ f = 0) : A ≫ f = t k • f := by
  obtain ⟨V⟩ := Semisimple.AlgebraicFrame.nonempty (k:=ℂ)
    (IsMultifusionCategory.semisimple (k:=ℂ) (z.rep ⊗ x.rep))
  have eq (l : L) (p : l.rep ⟶ z.rep ⊗ x.rep) :
      p ▷ x.rep ≫ A ≫ f = p ▷ x.rep ≫ (t k • f) := by
    rw [← assoc,← comp_whiskerRight,eigen,smul_whiskerRight,Linear.comp_smul,Linear.smul_comp]
    by_cases e : l = k
    · subst l; rfl
    by_cases n : p = 0
    · simp [n]
    simp [h _ (occurs_of_in n) e p]
  have split : (∑ l, V.π l ▷ x.rep ≫ V.ι l ▷ x.rep) = 𝟙 W := by
    simp only [← comp_whiskerRight,← sum_whiskerRight,V.total,id_whiskerRight]
  apply (cancel_epi (𝟙 W)).mp
  rw [← split,Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun l _ => by rw [assoc,eq,assoc]

theorem TwoPaths.mixes (h : TwoPaths r x z i j k) (a : Edge x.rep j i) (b : Edge x.rep k i) :
    ∃ (u : i.rep ⟶ j.rep ⊗ x.rep) (p : j.rep ⟶ z.rep ⊗ x.rep)
      (q : z.rep ⊗ x.rep ⟶ k.rep) (v : k.rep ⊗ x.rep ⟶ i.rep),
      u ≫ p ▷ x.rep ≫ B ≫ q ▷ x.rep ≫ v ≠ 0 := by
  by_contra! zero
  obtain ⟨⟨s⟩,⟨d⟩,only,ex⟩ := h
  obtain ⟨u⟩ := a
  obtain ⟨v⟩ := b
  rcases ex with ex|ex
  · have e : u.i ≫ s.i ▷ x.rep = 0 := by
      apply ex.input
      · rw [assoc,← comp_whiskerRight,eigen,smul_whiskerRight,Linear.comp_smul]
      apply last_input
      intro l hl ne p
      by_contra n
      have el := (only l hl (occurs_of_in n)).resolve_left ne
      subst l
      obtain ⟨q,eq⟩ := (IsMultifusionCategory.semisimple (k:=ℂ) _).simple_map_retract n
      simp only [assoc,zero] at eq
      exact id_nonzero _ eq.symm
    have ee := congrArg (fun w => w ≫ s.r ▷ x.rep ≫ u.r) e
    simp only [assoc,← comp_whiskerRight_assoc,s.retract,id_whiskerRight,id_comp,u.retract,
      zero_comp] at ee
    exact id_nonzero _ ee
  have e : d.r ▷ x.rep ≫ v.r = 0 := by
    apply ex.output
    · rw [← assoc,← comp_whiskerRight,eigen_out,smul_whiskerRight,Linear.smul_comp]
    apply last_output
    intro l hl ne p
    by_contra n
    have el := (only l hl (occurs_of_out n)).resolve_right ne
    subst l
    apply n
    apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k:=ℂ) _)
    intro m f
    change f ≫ _ = f ≫ (0 : j.rep ⊗ x.rep ⟶ i.rep)
    rw [comp_zero]
    by_contra nn
    have := isIso_of_hom_simple nn
    have eq : m = i := by simpa only [SimpleClass.of_rep] using
      SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ p ▷ x.rep ≫ B ≫ d.r ▷ x.rep ≫ v.r)⟩
    subst m
    exact nn (zero _ _ _ _)
  have ee := congrArg (fun w => (v.i ≫ d.i ▷ x.rep) ≫ w) e
  simp only [assoc,← comp_whiskerRight_assoc,d.retract,id_whiskerRight,id_comp,v.retract,
    comp_zero] at ee
  exact id_nonzero _ ee

end CatLib.BraidTower
