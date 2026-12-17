/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PivotalHeight
public import CatLib.FusionCategory.Sphericalization.GradingQuotient

/-! # A hierarchy of fusion categories by pivotal height, §§1–3

Ce Shen, December 16, 2026. The groups are written multiplicatively.
The slope convention is the dimension on the dual divided by the
dimension on the given simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory BalancedCover

/-- A complex fusion category, bundled for quantifying over families. -/
structure Model where
  C : Type 1
  [cat : Category.{0} C]
  [fusion : FusionCategory ℂ C]
  [ft : Fintype (SimpleClass C)]

attribute [instance] Model.cat Model.fusion Model.ft

namespace Model
variable (M : Model)
abbrev height := pivotalHeight M.C
abbrev rank := Nat.card (SimpleClass M.C)
abbrev group := semisimpleUniversalGradingGroup ℂ M.C
abbrev marked := markedGroup M.C
abbrev z := signDegree M.C
end Model

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Theorem A, first assertion. Compare a pivot with each normalized lift. -/
def theorem_A_characters : PivotalStructure C ≃
    {χ : Abelianization (markedGroup C) →* ℂˣ // χ (signMark C) = -1} :=
  pivotCharacterEquiv C

theorem theorem_A_slope (p : PivotalStructure C) (b : Bool) (i : SimpleClass C) :
    pivotalSlope ℂ p i =
      (((theorem_A_characters C p).1 (abDegree C (simpleClasses C (b,i))) : ℂ) ^ 2)⁻¹ :=
  pivotalSlope_eq_character C p b i

/-- Theorem A, minimum order. -/
theorem theorem_A {r : ℕ} (h : pivotalHeight C = r) :
    IsLeast (Set.range fun p : PivotalStructure C => orderOf (pivotalSlopeAut ℂ p)) (2 ^ r) := by
  simp_rw [orderOf_pivotalSlopeAut]
  exact pivotalHeight_min_order C h

/-- The intrinsic height criterion in terms of the slope automorphism. -/
theorem theorem_A_intrinsic (r : ℕ) :
    pivotalHeight C ≤ r ↔ ∃ p : PivotalStructure C, pivotalSlopeAut ℂ p ^ (2 ^ r : ℕ) = 1 := by
  simp_rw [pivotalSlopeAut_pow_eq_one_iff]
  exact pivotalHeight_le_iff C r

/-- Theorem A, sign degree criteria and endpoints of the hierarchy. -/
theorem theorem_A_trichotomy :
    (AdmitsPivotalStructure C ↔ signDegree C ∉ commutator (markedGroup C)) ∧
    (AdmitsSphericalStructure C ↔ signDegree C ∉ squareSubgroup (markedGroup C)) ∧
    (pivotalHeight C = ⊤ ↔ ¬ AdmitsPivotalStructure C) ∧
    (pivotalHeight C = 0 ↔ AdmitsSphericalStructure C) :=
  ⟨pivotal_iff_signDegree C, spherical_iff_signDegree C, pivotalHeight_eq_top_iff C,
    pivotalHeight_eq_zero_iff C⟩

end CatLib.PivotalHeight
