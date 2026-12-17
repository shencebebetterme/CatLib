/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:18:30 +08:00
-/
import CatLib.Models.GradedVec.Twist.TwinMultiplicity

/-! Standalone clients for Proposition II.7 of arXiv:2605.31602v2. -/

open CategoryTheory CatLib CatLib.TwistedDouble CatLib.TwistedGradedVec
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (u : IsUnitaryAssociator ω) (P : TwistedEtaleDatum ω)

-- The fixed-coset calculation is independent of the choice of representatives.
include h n in
example (s t : G ⧸ P.H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (ht : ∀ q, QuotientGroup.mk (t q) = q) :
    P.sectionCharacterWith s = P.sectionCharacterWith t := by
  funext a b
  exact (P.fluxCharacter_algebra_with h n s hs a b).symm.trans
    (P.fluxCharacter_algebra_with h n t ht a b)

-- The coset character in the paper's convention is the conjugate right character.
include h n u in
example (s : G ⧸ P.H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) (a b : G) :
    P.leftSectionCharacterWith s a b = star (P.sectionCharacter a b) := by
  rw [← P.inverseFluxCharacter_algebra_with h n s hs, inverseFluxCharacter_eq_star _ n u,
    P.fluxCharacter_algebra]

-- The apparently complex sum is a nonnegative integer and counts actual summands.
include u in
example (z : SimpleLabel ω) :
    ∃ m : ℕ, m = Module.finrank ℂ ((centerClassification h n z).rep ⟶ (P.algebra h n).X) ∧
      (m : ℂ) = (∑ a, ∑ b, star (labelCharacter z a b) * P.sectionCharacter a b) /
        Fintype.card G :=
  ⟨_, rfl, P.simpleMultiplicity h n u z⟩

-- The isomorphism in (II.13) is in the Drinfeld center.
include u in
example : ∃ m : SimpleLabel ω → ℕ, Nonempty ((P.algebra h n).X ≅ labelSum h n m) := by
  obtain ⟨m, iso, _⟩ := P.anyonDecomposition h n u
  exact ⟨m, iso⟩

#print axioms CatLib.ProjectiveRightAction.trace_symm
#print axioms CatLib.TwistedGradedVec.hom_finrank_eq_character_sum
#print axioms CatLib.TwistedGradedVec.hom_finrank_eq_hermitian_sum
#print axioms CatLib.TwistedDouble.labelCharacter_orthogonality
#print axioms CatLib.TwistedEtaleDatum.fluxCharacter_algebra_with
#print axioms CatLib.TwistedEtaleDatum.inverseFluxCharacter_algebra_with
#print axioms CatLib.TwistedEtaleDatum.simpleMultiplicity
#print axioms CatLib.TwistedEtaleDatum.simpleMultiplicityLeft
#print axioms CatLib.TwistedEtaleDatum.anyonDecomposition
