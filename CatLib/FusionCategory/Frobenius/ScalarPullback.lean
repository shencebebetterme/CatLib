/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:26:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockDescent

/-! # The pullback for scalar lifts

The subobject of §7 of Hexagon 2612.01644v2 can be formed before
embedding the image of the dual quotient in the ambient dual word.
This realizes both decompositions of a cup and scalar lifts in the
same pullback.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
    {P B Y : C} (q : P ⟶ B)

namespace ScalarLift

/-- Identify the image of the dual quotient with the dual of its target. -/
abbrev T := pullback (q ▷ (Bᘁ : C)) (η_ B (Bᘁ))

def scalar : T q ⟶ 𝟙_ C := pullback.snd _ _

def embed : T q ⟶ P ⊗ (Pᘁ : C) := pullback.fst _ _ ≫ P ◁ qᘁ

theorem condition :
    embed q ≫ q ▷ (Pᘁ : C) = scalar q ≫ η_ B (Bᘁ) ≫ B ◁ qᘁ := by
  rw [embed, Category.assoc, whisker_exchange, ← Category.assoc, pullback.condition,
    Category.assoc, scalar]

theorem split [IsSplitEpi q] : IsSplitEpi (scalar q) := by
  let i := section_ q
  have hi : i ≫ q = 𝟙 B := IsSplitEpi.id _
  have h : (η_ B (Bᘁ) ≫ i ▷ (Bᘁ : C)) ≫ q ▷ (Bᘁ : C) = 𝟙 _ ≫ η_ B (Bᘁ) := by
    rw [Category.assoc, ← comp_whiskerRight, hi, id_whiskerRight, Category.comp_id,
      Category.id_comp]
  exact IsSplitEpi.mk' ⟨pullback.lift _ _ h, pullback.lift_snd _ _ _⟩

omit [Abelian C] in
theorem mono_tensor_dual [IsSplitEpi q] (U : C) : Mono (U ◁ qᘁ) := by
  let i := section_ q
  have hi : i ≫ q = 𝟙 B := IsSplitEpi.id _
  have h : U ◁ qᘁ ≫ U ◁ iᘁ = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_rightAdjointMate, hi, rightAdjointMate_id, whiskerLeft_id]
  exact (IsSplitMono.mk' ⟨_, h⟩).mono

theorem mono [MonoidalPreadditive C] [Simple (𝟙_ C)] [IsSplitEpi q] (h : 𝟙 B ≠ 0) : Mono (embed q) := by
  let : Mono (η_ B (Bᘁ)) := (coevaluation_mono_evaluation_epi _ _ h).1
  let := mono_tensor_dual q P
  unfold embed
  infer_instance

/-- A decomposition of the inserted cup into a part killed by the
quotient and a part in the image of the dual gives a lift of the
original scalar. Conversely, a lift yields such a decomposition. -/
theorem decompose_iff [IsSplitEpi q] (a : Y ⟶ 𝟙_ C) (b : Y ⟶ P ⊗ (Pᘁ : C)) :
    (∃ u : Y ⟶ T q, u ≫ scalar q = a ∧ u ≫ embed q = b) ↔
    (∃ b₀ : Y ⟶ P ⊗ (Bᘁ : C), b₀ ≫ P ◁ qᘁ = b) ∧
    (a ≫ η_ P (Pᘁ) - b) ≫ q ▷ (Pᘁ : C) = 0 := by
  constructor
  · rintro ⟨u, rfl, rfl⟩
    refine ⟨⟨u ≫ pullback.fst _ _, Category.assoc _ _ _⟩, ?_⟩
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc,
      condition, ← coevaluation_comp_rightAdjointMate, sub_self]
  · rintro ⟨⟨b₀, rfl⟩, h⟩
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc,
      ← coevaluation_comp_rightAdjointMate, Category.assoc, whisker_exchange,
      ← Category.assoc, ← Category.assoc] at h
    let := mono_tensor_dual q B
    have eq := (cancel_mono (B ◁ (qᘁ : (Bᘁ : C) ⟶ (Pᘁ : C)))).mp h.symm
    exact ⟨pullback.lift _ _ eq, pullback.lift_snd _ _ _,
      by rw [embed, pullback.lift_fst_assoc]⟩

end ScalarLift

open ScalarLift
variable {p : PivotalStructure C} {Word : C → Prop} (s : WordNormBounds p Word)

/-- The quantitative part of Lemma 7.1 on the actual pullback. -/
theorem WordNormBounds.scalarLifts_iff :
    s.HasScalarLifts B ↔ ∀ {P : C}, Word P → ∀ (q : P ⟶ B), Epi q → ∀ ε : ℝ≥0, 1 < ε →
      ∃ Y, Word Y ∧ ∃ u : Y ⟶ T q, s.size (u ≫ embed q) < ε * s.size (u ≫ scalar q) := by
  constructor
  · intro h P hP q hq ε hε
    obtain ⟨Y, hY, t₀, a, -, he, hl⟩ := h hP q hq ε hε
    refine ⟨Y, hY, pullback.lift t₀ a he, ?_⟩
    rwa [embed, scalar, pullback.lift_fst_assoc, pullback.lift_snd]
  · intro h P hP q hq ε hε
    obtain ⟨Y, hY, u, hu⟩ := h hP q hq ε hε
    refine ⟨Y, hY, u ≫ pullback.fst _ _, u ≫ scalar q, ?_, ?_, ?_⟩
    · intro hz
      rw [hz, s.zero hY s.unit, mul_zero] at hu
      exact hu.not_ge bot_le
    · rw [Category.assoc, pullback.condition, Category.assoc, scalar]
    · rwa [Category.assoc]

end CatLib.Frobenius
