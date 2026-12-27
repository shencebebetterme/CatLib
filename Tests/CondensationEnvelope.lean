/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:08:04 +08:00
-/
import CatLib.TwoCategory.Classification.CondensationEnvelope

open CategoryTheory CatLib.HigherCategory.MultifusionClassification
universe u v w

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {E : Type v} [Category.{w} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {X Y Z : PreMultifusion k E}

example (X : PreMultifusion k E) :
    ∃ (Y Z : PreMultifusion k E) (i : X ⟶ Y) (j : Y ⟶ Z),
      PreMultifusion.IsEnvelope i ∧ PreMultifusion.IsEnvelope j ∧
        (j.hom.functor.fn 0 0).IsEquivalence := by
  obtain ⟨Y, i, hi⟩ := PreMultifusion.exists_envelope X
  obtain ⟨Z, j, hj⟩ := PreMultifusion.exists_envelope Y
  exact ⟨Y, Z, i, j, hi, hj, hj.equivalence hi.2⟩

example {i : X ⟶ Y} (hi : PreMultifusion.IsEnvelope i)
    (hz : Z.obj.toGrayCat.IsMultifusion) :
    let Q := (PreMultifusion.equivalences k E).Q
    ∀ f : Q.obj X ⟶ Q.obj Z, ∃! g : Q.obj Y ⟶ Q.obj Z, Q.map i ≫ g = f := by
  intro Q f
  obtain ⟨g, hg⟩ := (hi.universal hz).surjective f
  exact ⟨g, hg, fun _ he => (hi.universal hz).injective (he.trans hg.symm)⟩

#print axioms CatLib.bijective_precomp_localization
#print axioms PreMultifusion.exists_envelope
#print axioms PreMultifusion.IsEnvelope.universal
#print axioms PreMultifusion.IsEnvelope.unique_iso
#print axioms PreMultifusion.IsEnvelope.idempotent
