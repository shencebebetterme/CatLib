/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:26:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNorm

/-! # Partial traces in the marked target (Lemma 8.1)

Use the single norm of Lemma 7.1 on all words. Surjectivity of the
absolute value gives the scaling in the cyclic shift, including when
the iterated action is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]
    {r : Sizes D}
    {s : WordNormBounds ((SourceMark.tags (dual (k := k) F)).pivot p)
      (SourceMark.tags (dual (k := k) F)).Word}

local notation "T" => SourceMark.tags (dual (k := k) F)

/-- The cyclic shift bound uses only the scalar law, the bounded word
sums and the value group, independently of the quotient. -/
theorem Estimates.shifts [IsAlgClosed k] (h : Estimates p w F r s) (hr : Function.Surjective w)
    {X W B : (T).Obj} (hX : (T).Word X) (hW : (T).Word W)
    (L : X ⊗ B ⟶ B) (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B) :
    s.HasControlledShifts L π i := by
  let : MonoidalPreadditive (T).Obj := monoidalPreadditive_of_faithful (T).eval
  let : MonoidalLinear k (T).Obj := MonoidalLinear.ofFaithful k (T).eval
  refine s.shifts_of_word_sums h.sums w ?_ h.scalar hX hW L π i hi
  intro m hm A R hR
  obtain ⟨u,hu⟩ := hr R
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u hm
  exact ⟨z, by rw [← map_pow, hz, hu]; exact hR, by rw [← map_pow, hz, hu]⟩

/-- Lemma 8.1. For every word retract of any nonzero target,
the norm of the partial trace to the power `m` is controlled by
the norm of the corresponding iterate on words. -/
theorem lemma81 [IsAlgClosed k] (h : ScalarEstimates p w F r s) (hr : Function.Surjective w)
    {X W B : (T).Obj} (hX : (T).Word X) (hW : (T).Word W) (hn : 𝟙 B ≠ 0)
    (L : X ⊗ B ⟶ B) (π : W ⟶ B) (i : B ⟶ W) (hi : i ≫ π = 𝟙 B)
    (m : ℕ) (hm : 0 < m) :
    s.size (actionPartialTrace ((T).pivot p) L) ^ m ≤ s.size (iteratedAction L π m ≫ i) :=
  s.trace_pow_le hX (h.lifts B hn) (h.toEstimates.shifts hr hX hW L π i hi) m hm

end CatLib.Frobenius.CentralNorm
