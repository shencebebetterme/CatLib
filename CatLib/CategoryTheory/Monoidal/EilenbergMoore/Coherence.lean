/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:50:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Unit

/-! # Naturality and coherence of the algebra constraints -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right
variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right
attribute [local instance] left_iso right_iso
set_option backward.isDefEq.respectTransparency false

variable {A B D E H J : T.Algebra}

theorem natural_assoc_map (a : A ⟶ E) (b : B ⟶ H) (d : D ⟶ J) :
    times (times a b) d ≫ forward E H J =
      forward A B D ≫ times a (times b d) := by
  apply hom_ext
  apply (cancel_epi (q A B ▷ D.A)).mp
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,forward_eq_assoc,natural_assoc,natural,
    whiskerRight_comp_tensorHom_assoc,whiskerLeft_comp_tensorHom_assoc,natural,natural,
    ← tensorHom_comp_whiskerRight_assoc,← tensorHom_comp_whiskerLeft_assoc,
    forward_eq,associator_naturality_assoc]

theorem left_natural (a : A ⟶ B) :
    times (𝟙 (T.free.obj (𝟙_ C))) a ≫ (leftUnit B).hom = (leftUnit A).hom ≫ a := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (leftMap (𝟙_ C) A)).mp
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,← assoc,leftMap_nat,assoc,
    leftUnit_eq,leftUnit_eq_assoc,leftUnitor_naturality]

theorem right_natural (a : A ⟶ B) :
    times a (𝟙 (T.free.obj (𝟙_ C))) ≫ (rightUnit B).hom = (rightUnit A).hom ≫ a := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (rightMap (𝟙_ C) A)).mp
  rw [Monad.Algebra.comp_f,Monad.Algebra.comp_f,← assoc,rightMap_nat,assoc,
    rightUnit_eq,rightUnit_eq_assoc,rightUnitor_naturality]

theorem triangle_law (A B : T.Algebra) :
    forward A (T.free.obj (𝟙_ C)) B ≫ times (𝟙 A) (leftUnit B).hom =
      times (rightUnit A).hom (𝟙 B) := by
  apply hom_ext
  apply (cancel_epi (rightMap (𝟙_ C) A ▷ B.A)).mp
  rw [Monad.Algebra.comp_f,first_nat,← comp_whiskerRight_assoc,rightUnit_eq]
  unfold rightMap
  erw [comp_whiskerRight_assoc,forward_eq_assoc,second_nat,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,
    leftUnit_eq B,triangle_assoc]


theorem double_epi (A B : T.Algebra) (X Y : C) : Epi ((q A B ▷ X) ▷ Y) := by
  have e : (q A B ▷ X) ▷ Y = (α_ _ X Y).hom ≫ (q A B ▷ (X ⊗ Y)) ≫ (α_ _ X Y).inv := by
    rw [← assoc,← associator_naturality_left,assoc,Iso.hom_inv_id,comp_id]
  rw [e]
  infer_instance

theorem pentagon_law (A B D E : T.Algebra) :
    times (forward A B D) (𝟙 E) ≫ forward A (prod B D) E ≫ times (𝟙 A) (forward B D E) =
      forward (prod A B) D E ≫ forward A B (prod D E) := by
  apply hom_ext
  apply (cancel_epi (q (prod A B) D ▷ E.A)).mp
  let := double_epi A B D.A E.A
  apply (cancel_epi ((q A B ▷ D.A) ▷ E.A)).mp
  simp only [Monad.Algebra.comp_f]
  rw [forward_eq_assoc,associator_naturality_left_assoc,← whisker_exchange_assoc,
    forward_eq,first_nat_assoc,← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,
    assoc,forward_eq,comp_whiskerRight_assoc,comp_whiskerRight_assoc,
    forward_eq_assoc,second_nat,associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,
    assoc (q B D ▷ E.A),forward_eq,whiskerLeft_comp,assoc,pentagon_assoc,
    associator_naturality_right_assoc,whiskerLeft_comp,assoc]

end CatLib.MonoidalEM
