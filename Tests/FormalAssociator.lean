/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:50:50 +08:00
-/
import CatLib.FusionCategory.Deformation.FormalAssociator

/-! # Formal changes of associator for a fixed tensor bifunctor -/

open CategoryTheory MonoidalCategory CatLib CatLib.DavydovYetter
open CatLib.DavydovYetter.FormalAssociator

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

example (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) (ha : a 0 = unitGauge C)
    {n : ℕ} (hn : x.SolvesMod a n) : d₃ C k (x.obstruction a n) = 0 :=
  x.obstruction_closed k a ha hn

example (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C)) (ha : a 0 = unitGauge C)
    {n : ℕ} (hp : 0 < n) (hn : x.SolvesMod a n) :
    x.obstructionClass k a ha hn = 0 ↔
      ∃ b, (∀ i < n, b i = a i) ∧ x.SolvesMod b (n+1) :=
  x.obstructionClass_eq_zero_iff k a ha hp hn

example [Subsingleton (H3 C k)] (x : FormalAssociator C) :
    ∃ e : curriedTensor (FormalSeries C) ≅ curriedTensor (FormalSeries C),
      (∀ X Y, FormalSeries.coeff ((e.hom.app X).app Y) 0 = 𝟙 (X.obj ⊗ Y.obj)) ∧
      ∀ X Y Z, (e.hom.app X).app Y ▷ Z ≫ (e.hom.app (X ⊗ Y)).app Z ≫ (x.iso X Y Z).hom =
        (α_ X Y Z).hom ≫ X ◁ (e.hom.app Y).app Z ≫ (e.hom.app X).app (Y ⊗ Z) := by
  obtain ⟨g⟩ := x.rigidity_of_subsingleton_H3 k
  exact ⟨g.iso, g.reduces, g.intertwines⟩

#print axioms AssociatorDefect.pentagon_error
#print axioms obstruction_closed
#print axioms obstruction_sub
#print axioms obstructionClass_eq_zero_iff
#print axioms gaugeOfSolution
#print axioms rigidity_of_subsingleton_H3
