/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:24:16 +08:00
-/
import CatLib.Models.GradedVec.Twist.TwinConjugation

/-! Clients for the left-action formulas of Lemma II.5 and Corollary II.6. -/

open CatLib CategoryTheory

variable {G : Type} [Group G] {ω : G → G → G → ℂˣ} (P D : TwistedEtaleDatum ω)

-- The ambient coefficient recovers ε itself on its natural domain.
example (t : P.H) (a : P.F) : P.leftCoeff t a = P.ε t a :=
  P.leftCoeff_of_mem t.property a.property

variable [Fintype G] (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

-- One gauge simultaneously compares multiplication and the left action.
example (i : P.algebra h n ≅ D.algebra h n) (t : D.H) (a b : D.F) :
    ∃ (x : G) (c : G → ℂˣ),
      D.γ a b = c (a*b : G) / (c a * c b) * conjugationCochain ω x a b *
        P.mulCoeff (rightConjugation x a) (rightConjugation x b) ∧
      D.ε t a = c (t.val*a.val*t.val⁻¹) / c a * conjugationCochain ω x t a /
        conjugationCochain ω x (t.val*a.val*t.val⁻¹) t *
          P.leftCoeff (rightConjugation x t) (rightConjugation x a) := by
  obtain ⟨x, c, _, _, prod, act⟩ := (P.iso_iff_conjugate_left D h n).mp ⟨i⟩
  refine ⟨x, c, ?_, ?_⟩
  · exact (D.mulCoeff_of_mem a.property b.property).symm.trans
      (prod a a.property b b.property)
  · exact (D.leftCoeff_of_mem t.property a.property).symm.trans
      (act t t.property a a.property)

-- The Lagrangian criterion constructs an actual algebra isomorphism from
-- subgroup conjugacy and the product equation alone.
example (p : P.F = P.H) (d : D.F = D.H) (x : G) (c : G → ℂˣ)
    (st : D.H = P.stabilizerAt x)
    (prod : ∀ a ∈ D.H, ∀ b ∈ D.H, D.mulCoeff a b =
      c (a*b) / (c a * c b) * conjugationCochain ω x a b *
        P.mulCoeff (rightConjugation x a) (rightConjugation x b)) :
    Nonempty (P.algebra h n ≅ D.algebra h n) :=
  (P.lagrangian_iso_iff_conjugate_left D h n p d).mpr ⟨x, c, st, prod⟩

#print axioms CatLib.TwistedEtaleDatum.iso_iff_conjugate_left
#print axioms CatLib.TwistedEtaleDatum.iso_iff_unitary_conjugate_left
#print axioms CatLib.TwistedEtaleDatum.lagrangian_iso_iff_conjugate_left
#print axioms CatLib.TwistedEtaleDatum.lagrangian_iso_iff_unitary_conjugate_left
#print axioms CatLib.TwistedEtaleDatum.lt_of_restriction_left
