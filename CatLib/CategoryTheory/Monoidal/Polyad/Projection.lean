/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:16:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Oplax

/-! # Projection formulas over the identity algebras -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
class TensorExact (A : Type*) [Category* A] [MonoidalCategory A] : Prop where
  left (X : A) : Monad.PreservesColimitOfIsReflexivePair (tensorLeft X)
  right (X : A) : Monad.PreservesColimitOfIsReflexivePair (tensorRight X)

open Functor.OplaxMonoidal
variable [∀ i, MonoidalCategory (C i)] [T.Comonoidal]
variable [T.Exact]
attribute [local instance] Exact.preserves
variable [∀ i, TensorExact (C i)]
attribute [local instance] TensorExact.left TensorExact.right

variable (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c)

/-- Fusion after balancing the innermost variable. -/
theorem partial_left (h : T.LeftHopf) (X : C j) (Y : T.Fiber k) :
    IsIso (δ (T.F a) X (T.carrier b Y) ≫ (T.F a).obj X ◁ T.partialMul a b p Y) := by
  let := h a b p X ((T.F (𝟙 k)).obj Y.A)
  let := h a b p X Y.A
  apply (((T.presentation b Y).map (tensorLeft X)).map (T.F a)).iso
    ((T.presentation c Y).map (tensorLeft ((T.F a).obj X)))
    (T.leftFusion a b p X ((T.F (𝟙 k)).obj Y.A)) (T.leftFusion a b p X Y.A)
  all_goals
    dsimp only [leftFusion,src]
    erw [Category.assoc,← MonoidalCategory.whiskerLeft_comp,← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  · erw [T.assoc a b (𝟙 k) p (Category.id_comp b) p (Category.id_comp c)]
    rfl
  · erw [T.mul_nat]
    rfl
  · erw [T.partial_fac]

theorem left_projection (h : T.LeftHopf) (X : C j) (Y : T.Fiber j) :
    IsIso (δ (T.F a) X Y.A ≫ (T.F a).obj X ◁ T.π a Y) := by
  have e : (T.F a).map (T.insert Y).f ≫ T.partialMul a (𝟙 j) (Category.id_comp a) Y =
      T.π a Y := by
    change (T.F a).map ((T.unit j).app Y.A ≫ _) ≫ _ = _
    erw [Functor.map_comp,Category.assoc,T.partial_fac,T.right_assoc]
  have hi : IsIso (T.insert Y).f := (Monad.forget (T.diag j)).map_isIso (T.insert Y)
  have h' := T.partial_left a (𝟙 j) (Category.id_comp a) h X Y
  rw [← e,whiskerLeft_comp,δ_natural_right_assoc]
  exact IsIso.comp_isIso' inferInstance h'

theorem left_compose (h : T.LeftHopf) (X : C j) (Y : T.Fiber k) :
    IsIso ((T.F a).obj X ◁ (T.compose a b p Y).f) := by
  let := T.left_projection a h X ((T.arrow b).obj Y)
  rw [← isIso_comp_left_iff (δ (T.F a) X _ ≫ (T.F a).obj X ◁ T.π a ((T.arrow b).obj Y)) _]
  erw [Category.assoc,← whiskerLeft_comp,T.π_compose]
  exact T.partial_left a b p h X Y

theorem left_counit (h : T.LeftHopf) (X : C j) :
    IsIso ((T.F a).obj X ◁ (T.counit a).f) := by
  let := T.left_projection a h X (𝟙_ (T.Fiber j))
  rw [← isIso_comp_left_iff (δ (T.F a) X _ ≫ (T.F a).obj X ◁ T.π a (𝟙_ (T.Fiber j))) _]
  erw [Category.assoc,← whiskerLeft_comp,T.π_counit]
  rw [← isIso_comp_right_iff _ (ρ_ _).hom]
  erw [Category.assoc,right_unitality_hom]
  infer_instance

theorem left_action (h : T.LeftHopf) (X : C j) (Y : T.Fiber j) :
    IsIso (δ (T.F (𝟙 j)) X Y.A ≫ (T.F (𝟙 j)).obj X ◁ Y.a) := by
  have hi : IsIso (T.insert Y).f := (Monad.forget (T.diag j)).map_isIso (T.insert Y)
  rw [← isIso_comp_right_iff _ ((T.F (𝟙 j)).obj X ◁ (T.insert Y).f)]
  erw [Category.assoc,← whiskerLeft_comp,T.π_insert]
  exact T.left_projection (𝟙 j) h X Y

theorem left_split (h : T.LeftHopf) (X Y : T.Fiber j) :
    IsIso (T.split a X Y).f := by
  let := T.left_action h X.A Y
  let := T.left_projection a h ((T.F (𝟙 j)).obj X.A) Y
  let := T.left_projection a h X.A Y
  apply (T.presentation a (X ⊗ Y)).iso
    ((T.presentation a X).map (tensorRight (T.carrier a Y)))
    ((T.F a).map (δ (T.F (𝟙 j)) X.A Y.A ≫ (T.F (𝟙 j)).obj X.A ◁ Y.a) ≫
      δ (T.F a) _ Y.A ≫ (T.F a).obj _ ◁ T.π a Y)
    (δ (T.F a) X.A Y.A ≫ (T.F a).obj X.A ◁ T.π a Y)
  · unfold src
    erw [Functor.map_comp,Category.assoc,Category.assoc,Category.assoc,
      ← δ_natural_right_assoc,← whiskerLeft_comp_assoc,← T.balance,
      ← tensorHom_def',Comonoidal.mul_tensor_assoc,tensorHom_comp_whiskerLeft]
  · erw [Category.assoc,Category.assoc,whisker_exchange,δ_natural_left_assoc,
      ← Category.assoc,← Functor.map_comp,Category.assoc,← tensorHom_def']
    rfl
  · erw [T.π_split,Category.assoc,tensorHom_def']
    rfl

theorem partial_right (h : T.RightHopf) (X : C j) (Y : T.Fiber k) :
    IsIso (δ (T.F a) (T.carrier b Y) X ≫ T.partialMul a b p Y ▷ (T.F a).obj X) := by
  let := h a b p ((T.F (𝟙 k)).obj Y.A) X
  let := h a b p Y.A X
  apply (((T.presentation b Y).map (tensorRight X)).map (T.F a)).iso
    ((T.presentation c Y).map (tensorRight ((T.F a).obj X)))
    (T.rightFusion a b p ((T.F (𝟙 k)).obj Y.A) X) (T.rightFusion a b p Y.A X)
  all_goals
    dsimp only [rightFusion,src]
    erw [Category.assoc,← MonoidalCategory.comp_whiskerRight,← δ_natural_left_assoc,
      ← MonoidalCategory.comp_whiskerRight]
  · erw [T.assoc a b (𝟙 k) p (Category.id_comp b) p (Category.id_comp c)]
    rfl
  · erw [T.mul_nat]
    rfl
  · erw [T.partial_fac]

theorem right_projection (h : T.RightHopf) (X : C j) (Y : T.Fiber j) :
    IsIso (δ (T.F a) Y.A X ≫ T.π a Y ▷ (T.F a).obj X) := by
  have e : (T.F a).map (T.insert Y).f ≫ T.partialMul a (𝟙 j) (Category.id_comp a) Y =
      T.π a Y := by
    change (T.F a).map ((T.unit j).app Y.A ≫ _) ≫ _ = _
    erw [Functor.map_comp,Category.assoc,T.partial_fac,T.right_assoc]
  have hi : IsIso (T.insert Y).f := (Monad.forget (T.diag j)).map_isIso (T.insert Y)
  have h' := T.partial_right a (𝟙 j) (Category.id_comp a) h X Y
  rw [← e,comp_whiskerRight,δ_natural_left_assoc]
  exact IsIso.comp_isIso' inferInstance h'

theorem right_compose (h : T.RightHopf) (X : C j) (Y : T.Fiber k) :
    IsIso ((T.compose a b p Y).f ▷ (T.F a).obj X) := by
  let := T.right_projection a h X ((T.arrow b).obj Y)
  rw [← isIso_comp_left_iff (δ (T.F a) _ X ≫ T.π a ((T.arrow b).obj Y) ▷ (T.F a).obj X) _]
  erw [Category.assoc,← comp_whiskerRight,T.π_compose]
  exact T.partial_right a b p h X Y

theorem right_counit (h : T.RightHopf) (X : C j) :
    IsIso ((T.counit a).f ▷ (T.F a).obj X) := by
  let := T.right_projection a h X (𝟙_ (T.Fiber j))
  rw [← isIso_comp_left_iff (δ (T.F a) _ X ≫ T.π a (𝟙_ (T.Fiber j)) ▷ (T.F a).obj X) _]
  erw [Category.assoc,← comp_whiskerRight,T.π_counit]
  rw [← isIso_comp_right_iff _ (λ_ _).hom]
  erw [Category.assoc,left_unitality_hom]
  infer_instance

theorem right_action (h : T.RightHopf) (X : C j) (Y : T.Fiber j) :
    IsIso (δ (T.F (𝟙 j)) Y.A X ≫ Y.a ▷ (T.F (𝟙 j)).obj X) := by
  have hi : IsIso (T.insert Y).f := (Monad.forget (T.diag j)).map_isIso (T.insert Y)
  rw [← isIso_comp_right_iff _ ((T.insert Y).f ▷ (T.F (𝟙 j)).obj X)]
  erw [Category.assoc,← comp_whiskerRight,T.π_insert]
  exact T.right_projection (𝟙 j) h X Y

theorem right_split (h : T.RightHopf) (X Y : T.Fiber j) :
    IsIso (T.split a Y X).f := by
  let := T.right_action h X.A Y
  let := T.right_projection a h ((T.F (𝟙 j)).obj X.A) Y
  let := T.right_projection a h X.A Y
  apply (T.presentation a (Y ⊗ X)).iso
    ((T.presentation a X).map (tensorLeft (T.carrier a Y)))
    ((T.F a).map (δ (T.F (𝟙 j)) Y.A X.A ≫ Y.a ▷ (T.F (𝟙 j)).obj X.A) ≫
      δ (T.F a) Y.A _ ≫ T.π a Y ▷ (T.F a).obj _)
    (δ (T.F a) Y.A X.A ≫ T.π a Y ▷ (T.F a).obj X.A)
  · unfold src
    erw [Functor.map_comp,Category.assoc,Category.assoc,Category.assoc,
      ← δ_natural_left_assoc,← comp_whiskerRight_assoc,← T.balance,
      ← tensorHom_def,Comonoidal.mul_tensor_assoc,tensorHom_comp_whiskerRight]
    rfl
  · erw [Category.assoc,Category.assoc,← whisker_exchange,δ_natural_right_assoc,
      ← Category.assoc,← Functor.map_comp,Category.assoc,← tensorHom_def]
    rfl
  · erw [T.π_split,Category.assoc,tensorHom_def]
    rfl

end CatLib.Polyad
