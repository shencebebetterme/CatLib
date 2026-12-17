/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:42:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordSums

/-! # The cyclic shift construction in Lemma 8.1

The chosen-sum construction specializes to the standard biproduct
and its canonical coordinate maps.
See Hexagon 2612.01644v2, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordNormBounds
open CategoryTheory MonoidalCategory Limits
open scoped NNReal

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [HasFiniteBiproducts C] {p : PivotalStructure C}
    {Word : C → Prop} (s : WordNormBounds p Word)

/-- Closure of words under finite sums and contractivity of their coordinate
inclusions and projections. -/
structure DirectSumBounds : Prop where
  word : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → Word (⨁ U)
  incl : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, s.size (biproduct.ι U j) ≤ 1
  proj : ∀ {m : ℕ} (U : Fin m → C), (∀ j, Word (U j)) → ∀ j, s.size (biproduct.π U j) ≤ 1

theorem DirectSumBounds.hasWordSums {s : WordNormBounds p Word} (hs : s.DirectSumBounds) :
    s.HasWordSums := by
  intro m U hU
  refine ⟨⨁ U,hs.word U hU,Iso.refl _,fun j => ?_,fun j => ?_⟩
  · simpa using hs.incl U hU j
  · simpa using hs.proj U hU j

variable [MonoidalPreadditive C] {X W B : C}
variable {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]

/-- Construct the intertwining epimorphism and the norm-controlled shift.
Density of the scalar sizes to the `m`th power suffices for any strict
upper bound `R`, also when the return arrow is zero. -/
theorem hasControlledShifts (hs : s.DirectSumBounds) (v : AbsoluteValue k ℝ≥0)
    (dense : ∀ m : ℕ, 0 < m → ∀ {A R : ℝ≥0}, A < R → ∃ a : k, A < v a ^ m ∧ v a ^ m ≤ R)
    (scalar : ∀ {A D}, Word A → Word D → ∀ (a : k) (f : A ⟶ D), s.size (a • f) = v a * s.size f)
    (hX : Word X) (hW : Word W) (L : X ⊗ B ⟶ B)
    (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B) :
    s.HasControlledShifts L π i :=
  s.shifts_of_word_sums hs.hasWordSums v dense scalar hX hW L π i hi

/-- Lemma 8.1 given the word norm estimates and scalar lifts. With the
input `W` retracted onto `B`, the norm of the partial trace to the
`m`th power is at most the norm of the retracted `m`-fold action. -/
theorem partialTrace_pow_le (hs : s.DirectSumBounds) (v : AbsoluteValue k ℝ≥0)
    (dense : ∀ m : ℕ, 0 < m → ∀ {A R : ℝ≥0}, A < R → ∃ a : k, A < v a ^ m ∧ v a ^ m ≤ R)
    (scalar : ∀ {A D}, Word A → Word D → ∀ (a : k) (f : A ⟶ D), s.size (a • f) = v a * s.size f)
    (hX : Word X) (hW : Word W) (hl : s.HasScalarLifts B) (L : X ⊗ B ⟶ B)
    (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B) (m : ℕ) (hm : 0 < m) :
    s.size (actionPartialTrace p L) ^ m ≤ s.size (iteratedAction L π m ≫ i) :=
  s.trace_pow_le hX hl (s.hasControlledShifts hs v dense scalar hX hW L π i hi) m hm

end CatLib.Frobenius.WordNormBounds
