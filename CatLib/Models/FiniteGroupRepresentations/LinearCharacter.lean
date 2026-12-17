/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:44:18 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RepresentationTheory.FinGroupCharZero

/-! # Nontrivial character lines

The characters of a finite abelian group separate its elements. Applying this
to the abelianization gives a nontrivial complex representation of dimension
one for any nontrivial finite solvable group, as used in EGNO 9.15.7.
-/

@[expose] public section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
noncomputable section

/-- A nontrivial finite solvable group has a nontrivial complex character of degree one. -/
theorem exists_linearCharacter (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ χ : G →* ℂ, ∃ g, χ g ≠ 1 := by
  classical
  obtain ⟨g, _, hg⟩ := IsConcreteLE.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)
  have hn : Abelianization.of g ≠ 1 := by
    change g ∉ (Abelianization.of : G →* Abelianization G).ker
    rwa [Abelianization.ker_of]
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  let := Fintype.ofFinite (Additive (Abelianization G))
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero (a := Additive.ofMul (Abelianization.of g)) |>.mpr hn
  exact ⟨χ.toMonoidHom.comp Abelianization.of, g, hχ⟩

/-- The scalar representation associated to a complex linear character. -/
def characterLine {G : Type*} [Group G] (χ : G →* ℂ) : FDRep ℂ G :=
  FDRep.of ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp χ)

/-- The character of a character line is the original character. -/
theorem characterLine_character {G : Type*} [Group G] (χ : G →* ℂ) (g : G) :
    (characterLine χ).character g = χ g := by
  change LinearMap.trace ℂ ℂ (χ g • (1 : Module.End ℂ ℂ)) = χ g
  simp


/-- Each character line is simple, by character orthogonality. -/
theorem characterLine_simple {G : Type} [Group G] [Finite G] (χ : G →* ℂ) :
    Simple (characterLine χ) := by
  classical
  let := Fintype.ofFinite G
  apply (FDRep.simple_iff_char_is_norm_one _).mpr
  simp only [characterLine_character, ← map_mul, mul_inv_cancel, map_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

/-- The character line survives as a nonunit tensor-invertible object of the representation
category. Its distinction from the unit can be checked on a single group element. -/
theorem exists_nonunit_characterLine (G : Type) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ X : FDRep ℂ G, Simple X ∧ fusionFPDim ℂ X = 1 ∧ ¬ Nonempty (X ≅ 𝟙_ _) := by
  obtain ⟨χ, g, hχ⟩ := exists_linearCharacter G
  refine ⟨characterLine χ, characterLine_simple χ, ?_, ?_⟩
  · rw [fusionFPDim_eq_finrank]
    change (Module.finrank ℂ ℂ : ℝ) = 1
    simp
  · rintro ⟨e⟩
    have he := congrFun (FDRep.char_iso e) g
    rw [characterLine_character] at he
    apply hχ
    rw [he]
    change LinearMap.trace ℂ ℂ (1 : Module.End ℂ ℂ) = 1
    simp

end
end CatLib.FiniteGroupRepresentations
