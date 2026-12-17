/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:08:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarPullback

/-! # Cup decompositions with outer tensor factors

A right adjoint carries the defining pullback to the pullback used in
the middle contraction of §7. In particular this works with arbitrary
outer factors on either side, with no braiding assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ScalarLift
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
    {P B Y : C} (q : P ⟶ B) [IsSplitEpi q] {F G : C ⥤ C} (adj : G ⊣ F)

include adj

theorem decompose_outer (a : Y ⟶ F.obj (𝟙_ C)) (b : Y ⟶ F.obj (P ⊗ (Pᘁ : C))) :
    (∃ u : Y ⟶ F.obj (T q), u ≫ F.map (scalar q) = a ∧ u ≫ F.map (embed q) = b) ↔
    (∃ b₀ : Y ⟶ F.obj (P ⊗ (Bᘁ : C)), b₀ ≫ F.map (P ◁ qᘁ) = b) ∧
    (a ≫ F.map (η_ P (Pᘁ)) - b) ≫ F.map (q ▷ (Pᘁ : C)) = 0 := by
  have h := decompose_iff q ((adj.homEquiv _ _).symm a) ((adj.homEquiv _ _).symm b)
  rw [Preadditive.sub_comp, sub_eq_zero] at h ⊢
  simp only [← adj.homEquiv_naturality_right_symm] at h
  constructor
  · rintro ⟨u, rfl, rfl⟩
    obtain ⟨⟨b₀, hb⟩, he⟩ := h.mp
      ⟨(adj.homEquiv _ _).symm u, by rw [adj.homEquiv_naturality_right_symm],
        by rw [adj.homEquiv_naturality_right_symm]⟩
    refine ⟨⟨adj.homEquiv _ _ b₀, ?_⟩, (adj.homEquiv _ _).symm.injective he⟩
    rw [← adj.homEquiv_naturality_right, hb, Equiv.apply_symm_apply]
  · rintro ⟨⟨b₀, hb⟩, he⟩
    obtain ⟨u, hu, he'⟩ := h.mpr ⟨⟨(adj.homEquiv _ _).symm b₀, by
      rw [← adj.homEquiv_naturality_right_symm, hb]⟩, congrArg (adj.homEquiv _ _).symm he⟩
    refine ⟨adj.homEquiv _ _ u, ?_, ?_⟩
    · rw [← adj.homEquiv_naturality_right, hu, Equiv.apply_symm_apply]
    · rw [← adj.homEquiv_naturality_right, he', Equiv.apply_symm_apply]

theorem cup_parts (a : Y ⟶ F.obj (𝟙_ C)) :
    ∃ b : Y ⟶ F.obj (P ⊗ (Pᘁ : C)),
      (∃ b₀ : Y ⟶ F.obj (P ⊗ (Bᘁ : C)), b₀ ≫ F.map (P ◁ qᘁ) = b) ∧
        (a ≫ F.map (η_ P (Pᘁ)) - b) ≫ F.map (q ▷ (Pᘁ : C)) = 0 := by
  let : IsSplitEpi (scalar q) := split q
  let u := a ≫ F.map (section_ (scalar q))
  refine ⟨u ≫ F.map (embed q), (decompose_outer q adj _ _).mp ⟨u, ?_, rfl⟩⟩
  simp [u, ← F.map_comp]

omit [IsSplitEpi q] in
theorem cup_injective [MonoidalPreadditive C] [Simple (𝟙_ C)] (hn : 𝟙 P ≠ 0) :
    Function.Injective (fun a : Y ⟶ F.obj (𝟙_ C) => a ≫ F.map (η_ P (Pᘁ))) := by
  let : Mono (η_ P (Pᘁ)) := (coevaluation_mono_evaluation_epi _ _ hn).1
  intro a b he
  apply (adj.homEquiv _ _).symm.injective
  apply (cancel_mono (η_ P (Pᘁ))).mp
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm]
  exact congrArg _ he

end CatLib.Frobenius.ScalarLift
