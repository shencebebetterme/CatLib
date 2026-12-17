/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:57:36 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Rescale

/-! # The fourth obstruction to scalar correction of an associator

For an invertible natural reassociation with scalar pentagon defects, the
class `O₄ ∈ H⁴(G,kˣ)` vanishes precisely when rescaling by a three-cochain
makes every pentagon commute. Once a correction exists, its translates by
three-cocycles give all corrections.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.TensorReassociation
set_option backward.isDefEq.respectTransparency false

section Cochains
variable {G P : Type*} [Group G] [CommGroup P]

/-- The multiplicative bar differential `C³ → C⁴`. -/
def fourDifferential : (G → G → G → P) →* (G → G → G → G → P) where
  toFun := fourCoboundary
  map_one' := by ext; simp [fourCoboundary]
  map_mul' := by
    intro j l
    funext a b c d
    simp only [Pi.mul_apply, fourCoboundary, div_eq_mul_inv, mul_inv]
    ac_rfl

/-- Its kernel consists precisely of multiplicative associator cocycles. -/
theorem fourDifferential_eq_one_iff (j : G → G → G → P) :
    fourDifferential j = 1 ↔ IsAssociatorCocycle j := by
  constructor
  · intro h a b c d
    have e : fourCoboundary j a b c d = 1 := congrFun (congrFun (congrFun (congrFun h a) b) c) d
    rw [fourCoboundary, div_eq_one] at e
    rw [← e]
    ac_rfl
  · intro h
    funext a b c d
    change fourCoboundary j a b c d = 1
    rw [fourCoboundary, div_eq_one, h]
    ac_rfl

end Cochains

namespace GradedStructure.HasDefect
variable {k : Type*} [Field k] {G : Type*} [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {ω : G → G → G → G → kˣ} (h : D.HasDefect ω)

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

include h

/-- Relative to one successful correction `j`, precisely the translates
`j * z` with `z ∈ Z³(G,kˣ)` are successful. -/
theorem correction_mul_iff {j : G → G → G → kˣ} (hj : ∀ Z, (D.rescale j).PentagonAt Z)
    (z : G → G → G → kˣ) :
    (∀ Z, (D.rescale (j*z)).PentagonAt Z) ↔ IsAssociatorCocycle z := by
  rw [h.rescale_pentagon_iff] at hj ⊢
  change ω * fourDifferential (j*z) = 1 ↔ _
  rw [map_mul, ← mul_assoc]
  change ω * fourDifferential j = 1 at hj
  rw [hj, one_mul, fourDifferential_eq_one_iff]

/-- A correction relative to a fixed one has a unique ratio, a three-cocycle. -/
theorem correction_ratio_iff {j : G → G → G → kˣ} (hj : ∀ Z, (D.rescale j).PentagonAt Z)
    (l : G → G → G → kˣ) :
    (∀ Z, (D.rescale l).PentagonAt Z) ↔ IsAssociatorCocycle (l/j) := by
  simpa only [mul_div_cancel] using h.correction_mul_iff hj (l/j)

end GradedStructure.HasDefect

namespace GradedStructure.HasDefect
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {ω : G → G → G → G → kˣ} (h : D.HasDefect ω)

/-- The class in Mathlib's fourth group cohomology of the scalar pentagon defect. -/
def obstruction₄ (h : D.HasDefect ω) : groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  h.cocycle.cohomologyClass

/-- Rescaling the associator leaves the fourth obstruction class unchanged. -/
theorem obstruction₄_rescale (j : G → G → G → kˣ) :
    (h.rescale j).obstruction₄ = h.obstruction₄ :=
  ((h.rescale j).cocycle.cohomologyClass_eq_iff h.cocycle).mpr ⟨j, fun _ _ _ _ => rfl⟩

/-- Vanishing detects the existence of an actual natural reassociation
`j • α` on the same tensor product satisfying every pentagon. -/
theorem obstruction₄_eq_zero_iff :
    h.obstruction₄ = 0 ↔ ∃ j : G → G → G → kˣ, ∀ Z, (D.rescale j).PentagonAt Z := by
  rw [obstruction₄, h.cocycle.cohomologyClass_eq_zero_iff]
  constructor
  · rintro ⟨j,hj⟩
    have e : ω = fourDifferential j := by funext a b c d; exact hj a b c d
    refine ⟨j⁻¹, (h.rescale_pentagon_iff _).mpr ?_⟩
    change ω * fourDifferential j⁻¹ = 1
    rw [e, map_inv, mul_inv_cancel]
  · rintro ⟨j,hj⟩
    have e : ω * fourDifferential j = 1 := (h.rescale_pentagon_iff j).mp hj
    have eq : ω = fourDifferential j⁻¹ := by rw [map_inv]; exact eq_inv_of_mul_eq_one_left e
    exact ⟨j⁻¹, fun a b c d => congrFun (congrFun (congrFun (congrFun eq a) b) c) d⟩

end GradedStructure.HasDefect
end CatLib.TensorReassociation
