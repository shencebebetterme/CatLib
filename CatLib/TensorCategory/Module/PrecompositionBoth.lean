/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:38:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.DetectEquivalence

/-! # Detecting equivalences by opposite comparisons

A comparison in each direction which is fully faithful on precomposition
suffices in finite split semisimple categories. The composites give two
endomorphisms to which the finite simple-class argument applies.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type*} [Field k] {X Y Z : Type u}
    [Category.{v} X] [Category.{v} Y] [Category.{v} Z]
    [Abelian X] [Abelian Y] [Abelian Z] [Linear k X] [Linear k Y] [Linear k Z]

/-- Precomposition is fully faithful when tested on right-exact linear functors to any target. -/
def HasFullyFaithfulRestriction (k : Type*) [Field k] [Linear k Y] (J : X ⥤ Y) : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A] [Linear k A] {F G : Y ⥤ A},
    rightExactLinear k Y A F → rightExactLinear k Y A G →
    ∀ a : J ⋙ F ⟶ J ⋙ G, ∃! t : F ⟶ G, Functor.whiskerLeft J t = a

omit [Abelian X] [Linear k X] in
/-- Restriction along a composite acts by successive restriction. -/
theorem HasFullyFaithfulRestriction.comp {J : X ⥤ Y} {K : Y ⥤ Z}
    (j : HasFullyFaithfulRestriction k J) (l : HasFullyFaithfulRestriction k K)
    (hK : rightExactLinear k Y Z K) : HasFullyFaithfulRestriction k (J ⋙ K) := by
  intro A _ _ _ F G f g a
  obtain ⟨b,hb,ub⟩ := j (rightExactLinear_comp k A hK f) (rightExactLinear_comp k A hK g) a
  obtain ⟨t,ht,ut⟩ := l f g b
  refine ⟨t, ?_, fun s hs => ut s (ub (Functor.whiskerLeft K s) hs)⟩
  exact (congrArg (Functor.whiskerLeft J) ht).trans hb

/-- For finite split semisimple categories, fully faithful restriction in
both directions makes the two underlying comparisons equivalences. -/
theorem isEquivalence_of_mutual_restriction
    [FiniteAbelianCategory k X] [FiniteAbelianCategory k Y]
    (ssX : ∀ x : X, IsFiniteSemisimple x) (splitX : IsSplit k X)
    (ssY : ∀ y : Y, IsFiniteSemisimple y) (splitY : IsSplit k Y)
    (J : X ⥤ Y) (K : Y ⥤ X) (hJ : rightExactLinear k X Y J) (hK : rightExactLinear k Y X K)
    (j : HasFullyFaithfulRestriction k J) (l : HasFullyFaithfulRestriction k K) :
    J.IsEquivalence := by
  let : (J ⋙ K).IsEquivalence := isEquivalence_of_precomposition ssX splitX _
    (rightExactLinear_comp k X hJ hK) (j.comp l hK)
  let : (K ⋙ J).IsEquivalence := isEquivalence_of_precomposition ssY splitY _
    (rightExactLinear_comp k Y hK hJ) (l.comp j hJ)
  let : J.Faithful := Functor.Faithful.of_comp J K
  let : K.Faithful := Functor.Faithful.of_comp K J
  let : K.Full := Functor.Full.of_comp_faithful K J
  exact ⟨inferInstance, Functor.Full.of_comp_faithful J K, Functor.essSurj_of_comp_fully_faithful J K⟩

end CatLib
