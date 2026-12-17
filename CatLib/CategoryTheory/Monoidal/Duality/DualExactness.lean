/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.TensorStructure

/-! # Exactness of dualization with one-sided duals -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib

variable {C : Type*} [Category* C] [Abelian C]

/-- Test exactness of a reversed sequence by transposing maps into and out of its terms. -/
private theorem shortExact_of_transpose (D : C → C) (mate : ∀ {X Y : C}, (X ⟶ Y) → (D Y ⟶ D X))
    (I : C) (P Q : C → C ⥤ C) [∀ W, (P W).PreservesZeroMorphisms] [∀ W, (Q W).PreservesZeroMorphisms]
    (E : ∀ W X, (W ⟶ D X) ≃ ((P W).obj X ⟶ I))
    (z : ∀ W X, E W X 0 = 0)
    (en : ∀ {W X Y : C} (h : W ⟶ D Y) (f : X ⟶ Y), E W X (h ≫ mate f) = (P W).map f ≫ E W Y h)
    (L : ∀ W X, (D X ⟶ W) → (I ⟶ (Q W).obj X)) (li : ∀ W X, Function.Injective (L W X))
    (ln : ∀ {W X Y : C} (f : X ⟶ Y) (h : D X ⟶ W), L W Y (mate f ≫ h) = L W X h ≫ (Q W).map f)
    (S : ShortComplex C) (w : mate S.g ≫ mate S.f = 0)
    (p : ∀ W, (S.map (P W)).ShortExact) (q : ∀ W, (S.map (Q W)).ShortExact) :
    (ShortComplex.mk (mate S.g) (mate S.f) w).ShortExact := by
  have m : Mono (mate S.g) := ⟨fun {W} a b h => by
    apply (E W _).injective
    have : Epi ((P W).map S.g) := (p W).epi_g
    exact (cancel_epi ((P W).map S.g)).1 (by simpa only [en] using congrArg (E W _) h)⟩
  have e : Epi (mate S.f) := ⟨fun {W} a b h => by
    apply li W _
    have : Mono ((Q W).map S.f) := (q W).mono_f
    exact (cancel_mono ((Q W).map S.f)).1 (by simpa only [ln] using congrArg (L W _) h)⟩
  refine ShortComplex.ShortExact.mk' ((ShortComplex.mk _ _ w).exact_of_f_is_kernel ?_) m e
  apply KernelFork.IsLimit.ofι'
  intro W h hh
  have hzero : (P W).map S.f ≫ E W _ h = 0 := by rw [← en, hh, z]
  obtain ⟨u, hu⟩ := CokernelCofork.IsColimit.desc' (p W).gIsCokernel (E W _ h) hzero
  refine ⟨(E W _).symm u, (E W _).injective ?_⟩
  rw [en, Equiv.apply_symm_apply]
  exact hu

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- Transposition of a map into a right dual across evaluation. -/
private def intoRight (W X : C) [HasRightDual X] : (W ⟶ Xᘁ) ≃ (W ⊗ X ⟶ 𝟙_ C) :=
  (λ_ (Xᘁ)).symm.homToEquiv.trans (tensorRightHomEquiv W X (Xᘁ) (𝟙_ C)).symm

omit [Abelian C] [MonoidalPreadditive C] in
private theorem intoRight_apply (W X : C) [HasRightDual X] (f : W ⟶ Xᘁ) :
    intoRight W X f = f ▷ X ≫ ε_ X (Xᘁ) := by
  apply (tensorRightHomEquiv W X (Xᘁ) (𝟙_ C)).injective
  simp [intoRight]

/-- Transposition of a map into a left dual across evaluation. -/
private def intoLeft (W X : C) [HasLeftDual X] : (W ⟶ ᘁX) ≃ (X ⊗ W ⟶ 𝟙_ C) :=
  (ρ_ (ᘁX)).symm.homToEquiv.trans (tensorLeftHomEquiv W (ᘁX) X (𝟙_ C)).symm

omit [Abelian C] [MonoidalPreadditive C] in
private theorem intoLeft_apply (W X : C) [HasLeftDual X] (f : W ⟶ ᘁX) :
    intoLeft W X f = X ◁ f ≫ ε_ (ᘁX) X := by
  apply (tensorLeftHomEquiv W (ᘁX) X (𝟙_ C)).injective
  simp [intoLeft]

variable (k : Type*) [Field k] [Linear k C] [MultiringCategory k C]
include k

/-- EGNO 4.2.9, with mathlib's right duals. The mates of a short exact sequence are short exact. -/
theorem rightDual_shortExact [RightRigidCategory C] (S : ShortComplex C) (hs : S.ShortExact) :
    (ShortComplex.mk (S.gᘁ) (S.fᘁ) (by rw [← comp_rightAdjointMate, S.zero]; simp [rightAdjointMate])).ShortExact := by
  apply shortExact_of_transpose (fun X : C => (Xᘁ : C)) (fun f => rightAdjointMate f) (𝟙_ C) tensorLeft tensorRight (fun W X => intoRight W X)
    (fun W X => by simp [intoRight_apply]) _ (fun W X h => η_ X (Xᘁ) ≫ X ◁ h) _ _
    S _ (fun W => MultiringCategory.exact_left (k := k) W S hs) (fun W => MultiringCategory.exact_right (k := k) W S hs)
  · intro W X Y h f
    change intoRight W X (h ≫ fᘁ) = W ◁ f ≫ intoRight W Y h
    simp only [intoRight_apply, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
    rw [whisker_exchange_assoc]
  · intro W X a b h
    apply (cancel_epi (ρ_ (Xᘁ)).hom).1
    simpa using congrArg (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ) W).symm h
  · intro W X Y f h
    change η_ Y (Yᘁ) ≫ Y ◁ (fᘁ ≫ h) = (η_ X (Xᘁ) ≫ X ◁ h) ≫ f ▷ W
    simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, coevaluation_comp_rightAdjointMate]
    rw [Category.assoc, Category.assoc, whisker_exchange]

/-- EGNO 4.2.9, with mathlib's left duals. -/
theorem leftDual_shortExact [LeftRigidCategory C] (S : ShortComplex C) (hs : S.ShortExact) :
    (ShortComplex.mk (ᘁS.g) (ᘁS.f) (by rw [← comp_leftAdjointMate, S.zero]; simp [leftAdjointMate])).ShortExact := by
  apply shortExact_of_transpose (fun X : C => (ᘁX : C)) (fun f => leftAdjointMate f) (𝟙_ C) tensorRight tensorLeft (fun W X => intoLeft W X)
    (fun W X => by simp [intoLeft_apply]) _ (fun W X h => η_ (ᘁX : C) X ≫ h ▷ X) _ _
    S _ (fun W => MultiringCategory.exact_right (k := k) W S hs) (fun W => MultiringCategory.exact_left (k := k) W S hs)
  · intro W X Y h f
    change intoLeft W X (h ≫ ᘁf) = f ▷ W ≫ intoLeft W Y h
    simp only [intoLeft_apply, MonoidalCategory.whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation]
    rw [whisker_exchange_assoc]
  · intro W X a b h
    apply (cancel_epi (λ_ (ᘁX)).hom).1
    simpa using congrArg (tensorRightHomEquiv (𝟙_ C) (ᘁX) X W).symm h
  · intro W X Y f h
    change η_ (ᘁY : C) Y ≫ (leftAdjointMate f ≫ h) ▷ Y = (η_ (ᘁX : C) X ≫ h ▷ X) ≫ W ◁ f
    simp only [comp_whiskerRight, ← Category.assoc, coevaluation_comp_leftAdjointMate]
    rw [Category.assoc, Category.assoc, whisker_exchange]

end CatLib
