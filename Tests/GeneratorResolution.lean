/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:30:45 +08:00
-/
import CatLib.TensorCategory.Ribbon.GeneratorResolution

/-! # From local products to all summands of sums of words -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CatLib
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

noncomputable section
variable {I J : Type} {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    {V : Type*} [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
    [TensorStable t.relation] (S : I → C) (G : J → C)

example (v : I) (vac : 𝟙_ C ≅ S v)
    (step : ∀ i j, ∃ (n : ℕ) (a : Fin n → I) (Z : C),
      (∀ f, t.tr Z f = 0) ∧ Nonempty (S i ⊗ G j ≅ (⨁ fun l => S (a l)) ⊞ Z))
    (gen : ∀ X, ∃ (n : ℕ) (w : Fin n → List J),
      Nonempty (Retract X (⨁ fun l => generatorWord G (w l))))
    (survive : ∀ i, t.tr (S i) (𝟙 _) ≠ 0)
    (scalars : ∀ i, Function.Surjective (algebraMap k (End (S i))))
    (orthogonal : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0) :
    SchurGenerators k I t.Quot := by
  apply t.schurGeneratorsOfWords S G survive scalars
  · intro i j h f
    rw [orthogonal i j h f]
    exact Submodule.zero_mem _
  · exact ((Resolves.single S v).of_retract ⟨vac.hom, vac.inv, vac.hom_inv_id⟩).map t.project
  · intro i j
    obtain ⟨n,a,Z,hZ,⟨e⟩⟩ := step i j
    exact t.resolves_of_split S a e hZ
  · intro X
    obtain ⟨n,w,⟨r⟩⟩ := gen X
    exact Resolves.of_sum_retract w r

#print axioms CatLib.CyclicTrace.schurGeneratorsOfWords
#print axioms CatLib.CyclicTrace.resolves_of_split
#print axioms CatLib.CyclicTrace.resolves_of_radical
