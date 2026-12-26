/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Images and products of split monads and of linear squares.
-/
public import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
public import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Descent

@[expose] public section
/-! # Images and products of split monads -/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {E : Type u₁} [Bicategory.{w₁, v₁} E]
  {a c a' c' : D} {p : a ⟶ a} {μ : p ≫ p ⟶ p} {η : 𝟙 a ⟶ p} {l : a ⟶ c}

namespace Codescent

/-- The image of a split monad. -/
def map (S : Codescent μ η l) (T : D ⥤ᵖ E) :
    Codescent (mapMul T μ) ((T.mapId a).inv ≫ T.map₂ η) (T.map l) where
  r := T.map S.r
  ε := (T.mapComp S.r l).inv ≫ T.map₂ S.ε ≫ (T.mapId c).hom
  s := (T.mapId c).inv ≫ T.map₂ S.s ≫ (T.mapComp S.r l).hom
  ψ := (T.mapComp l S.r).symm ≪≫ T.map₂Iso S.ψ
  s_ε := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← T.map₂_comp_assoc, S.s_ε]
    simp
  one_ψ := by
    have h := congrArg T.map₂ S.one_ψ
    simp [T.map₂_whisker_left, T.map₂_whisker_right, T.map₂_associator, T.map₂_left_unitor,
      T.map₂_right_unitor] at h ⊢
    simp [h]
  mul_ψ := by
    have h := congrArg T.map₂ S.mul_ψ
    simp [mapMul, T.map₂_whisker_left, T.map₂_whisker_right, T.map₂_associator,
      T.map₂_left_unitor, map₂_associator_inv'] at h ⊢
    rw [← cancel_epi ((T.map l ≫ T.map S.r) ◁ (T.mapComp l S.r).hom),
      ← cancel_epi ((T.mapComp l S.r).hom ▷ T.map (l ≫ S.r))]
    simp only [comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [h]
    conv_rhs => rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc]
    simp

/-- The action of an image is the image of the action. -/
theorem map_act (S : Codescent μ η l) (T : D ⥤ᵖ E) :
    (S.map T).act = (T.mapComp p l).inv ≫ T.map₂ S.act := by
  simp [act, map, T.map₂_whisker_left, T.map₂_whisker_right,
    T.map₂_associator, T.map₂_right_unitor]

end Codescent

variable {p' : a' ⟶ a'} {l' : a' ⟶ c'} {act : p ≫ l ⟶ l} {act' : p' ≫ l' ⟶ l'} {u : a ⟶ a'}
  {v : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'} {σ : l ≫ v ≅ u ≫ l'}

end HigherFusion.Reduction
