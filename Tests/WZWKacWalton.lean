/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:39:12 +08:00
-/
import CatLib.Models.WZW.AlcoveFusion
import CatLib.Modular.WZW.Multiplicity

open CatLib CatLib.WZW CategoryTheory MonoidalCategory

noncomputable section

variable {t : DynkinType} {k : ℕ} (a b c : Weight t k)

example {l : ℕ} (y : Weight t l) :
    t.character l a.val y * t.character l b.val y =
      ∑ d : Weight t (t.level a.val + t.level b.val),
        (a.classicalMultiplicity b d.val : ℂ) * t.character l d.val y := by
  simp only [Weight.cast_classicalMultiplicity]
  exact a.character_product b y

example (ℓ : ℕ) (hℓ : Odd ℓ) :
    (Function.support fun p : t.WeylGroup × t.rootTranslations =>
      t.weylSign p.1 *
        (a.classicalMultiplicityAt b (c.periodDot t.rootTranslations ℓ p) : ℤ)).Finite :=
  a.rootRacah_finite b c ℓ (by obtain ⟨j,rfl⟩ := hℓ; omega)

example :
    (Function.support fun p : t.AffineIndex =>
      t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ)).Finite :=
  a.affineRacah_finite b c

example :
    let m := quantumModel t k
    (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℤ) =
      ∑ᶠ p : t.AffineIndex, t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ) :=
  quantumModel_kacWalton a b c

/-- A nontrivial affine sum, checked against the independent A₂ character table. -/
example :
    let a := A2Adjoint.adjoint
    (∑ᶠ p : (DynkinType.A 2).AffineIndex, (DynkinType.A 2).weylSign p.1 *
      (a.classicalMultiplicityAt a (a.affineDot p) : ℤ)) = 2 := by
  have h := Weight.kacWalton_finsum A2Adjoint.adjoint A2Adjoint.adjoint A2Adjoint.adjoint
  rw [A2Adjoint.multiplicity] at h
  exact_mod_cast h.symm

example : Model t k := AlcoveQuotient.model t k

example :
    (Module.finrank ℂ (alcoveSimple c ⟶ alcoveSimple a ⊗ alcoveSimple b) : ℤ) =
      ∑ᶠ p : t.AffineIndex, t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ) :=
  AlcoveQuotient.kacWalton t k a b c

#print axioms Weight.classicalMultiplicity_eq
#print axioms Weight.character_product
#print axioms Weight.rootRacah_finite
#print axioms Weight.affineRacah_finite
#print axioms Weight.kacWalton_finsum
#print axioms classicalMultiplicity_finrank
#print axioms quantumModel_kacWalton
#print axioms Weight.rootRacah_coefficient
#print axioms AlcoveQuotient.model
#print axioms AlcoveQuotient.normalizedS
#print axioms AlcoveQuotient.kacWalton
#print axioms AlcoveQuotient.verlinde
