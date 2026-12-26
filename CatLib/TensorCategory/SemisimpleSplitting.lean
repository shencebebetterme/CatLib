/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.Recognition
/-
Semisimplicity and finite length from splitting off simple summands.
-/
public import CatLib.TensorCategory.SemisimpleDirectSum

@[expose] public section
open CatLib
/-!
# Splitting off simple summands

Lemmas about `CatLib.HasSimpleBiproduct` and `CatLib.HasFiniteLength` in a preadditive
category:

* a zero object is semisimple;
* the point of a binary biproduct bicone of a simple object and a semisimple object is
  semisimple;
* if a natural-number measure of objects drops whenever a simple subobject that is a direct
  summand is divided out, and every non-zero object has such a subobject, then every object
  is semisimple and has finite length.

The last lemma is the induction behind the semisimplicity of the finite-dimensional
representations of a finite group in good characteristic.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Splitting off simple summands. Let `d` assign a natural number to each object, and suppose
that every non-zero object `X` receives a split monomorphism from a simple object whose
cokernel has a smaller value of `d` than `X`. Then every object is semisimple and has finite
length. -/
theorem isSemisimpleObject_and_hasFiniteLength_of_splitting (d : C → ℕ)
    (h : ∀ X : C, ¬ IsZero X → ∃ (S : C) (i : S ⟶ X) (c : CokernelCofork i),
      Simple S ∧ IsSplitMono i ∧ Nonempty (IsColimit c) ∧ d c.pt < d X) (X : C) :
    HasSimpleBiproduct X ∧ HasFiniteLength X := by
  induction hn : d X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hX : IsZero X
    · exact ⟨HasSimpleBiproduct.of_isZero hX, HasFiniteLength.zero X hX⟩
    · obtain ⟨S, i, c, hS, hi, ⟨hc⟩, hd⟩ := h X hX
      obtain ⟨hss, hfl⟩ := ih (d c.pt) (hn ▸ hd) c.pt rfl
      let b := binaryBiconeOfIsSplitMonoOfCokernel hc
      have hb : b.IsBilimit := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel hc
      refine ⟨HasSimpleBiproduct.of_binaryBicone b hb (.of_simple _) hss, ?_⟩
      let S := ShortComplex.mk b.inr b.fst b.inr_fst
      let split : S.Splitting :=
        { r := b.snd
          s := b.inl
          f_r := b.inr_snd
          s_g := b.inl_fst
          id := (add_comm _ _).trans (IsBilimit.binary_total hb) }
      exact hfl.snoc_of_splitting split hS

end CatLib.TensorCategory
