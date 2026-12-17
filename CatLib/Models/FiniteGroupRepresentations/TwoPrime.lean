/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:04:29 +08:00
-/
module

public import CatLib.GroupTheory.TwoPrimeSolvable
public import CatLib.Models.FiniteGroupRepresentations.LinearCharacter

/-! # Character lines for groups of two-prime order -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CatLib.FiniteGroupRepresentations

/-- A nontrivial finite group of order dividing `p^a q^b` has a nontrivial complex line. -/
theorem FiniteGroupRepresentations.exists_characterLine_of_two_prime_order
    (G : Type) [Group G] [Finite G] [Nontrivial G] {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (size : Nat.card G ∣ p^a * q^b) :
    ∃ X : FDRep ℂ G, Simple X ∧ fusionFPDim ℂ X = 1 ∧ ¬ Nonempty (X ≅ 𝟙_ _) := by
  let := FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq G size
  exact FiniteGroupRepresentations.exists_nonunit_characterLine G

end CatLib
