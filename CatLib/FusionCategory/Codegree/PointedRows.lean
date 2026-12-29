/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:44:55 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.DistinguishedRows
public import CatLib.FusionCategory.Grading.SmallOrbits

/-! # Character rows supported on the invertible objects

When all invertibles fix all noninvertibles, every complex character
is either trivial on the group or is supported there. The latter rows
have codegree equal to the group order. Summing the unit-column
identities on the group counts them without choosing roots of unity.

This is the character calculation in S. Palcoux,
hexagon 2611.00986v3, §7.1, p. 14, here without a rank restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory ClosedSimpleClasses GrothendieckRing CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
set_option quotPrecheck false
local notation "S" => Finset.univ.filter (invertibles ℂ C).mem

/-- Group characters extended by zero outside the pointed part. -/
def PointedRow (ψ : R) : Prop :=
  ∀ j : I, ¬ IsTensorInvertible j.rep → ψ (of j.rep) = 0

theorem PointedRow.codegree {ψ : R} (h : PointedRow ψ) :
    dualCodegree ψ = ((S).card : ℂ) := by
  have eq (i : I) : ψ (of i.rep) * ψ (of (i.repᘁ : C)) =
      if (P).mem i then 1 else 0 := by
    split_ifs with hi
    · obtain ⟨_,_⟩ := (show IsTensorInvertible i.rep from hi).pairing_isIso (i.repᘁ : C)
      rw [← map_mul,← of_tensor,← of_iso (asIso (η_ i.rep (i.repᘁ : C))),of_unit,map_one]
    · rw [h i hi,zero_mul]
  simp_rw [dualCodegree,eq]
  rw [← Finset.sum_filter]
  simp

theorem PointedRow.sum_zero {ψ : R} (h : PointedRow ψ) (x : I)
    (nx : ¬ IsTensorInvertible x.rep) : ∑ j ∈ S, ψ (of j.rep) = 0 := by
  have ne : ψ ≠ d := by
    intro he
    have n := h x nx
    rw [he] at n
    simp [show fusionFPDim ℂ x.rep ≠ 0 from (fusionFPDim_rep_pos ℂ x).ne'] at n
  have e := cross_character ψ d
  rw [ite_eq_right ne] at e
  apply Eq.trans _ e
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (P).mem i
  · simp [hi,fusionFPDim_rep_of_invertible ℂ i hi]
  · simp [hi,h i hi]

omit [Fintype I] in
theorem pointedRow_of_not_trivial
    (fix : ∀ i : I, ¬ IsTensorInvertible i.rep → (P) ≤ leftStabilizer ℂ i.rep)
    (ψ : R) {g : I} (inv : IsTensorInvertible g.rep) (ne : ψ (of g.rep) ≠ 1) :
    PointedRow ψ := by
  intro i hi
  obtain ⟨e⟩ := (fix i hi inv).2
  by_contra nz
  apply ne
  apply mul_right_cancel₀ nz
  rw [← map_mul,← of_tensor,of_iso e,one_mul]

theorem card_pointedRows
    (fix : ∀ i : I, ¬ IsTensorInvertible i.rep → (P) ≤ leftStabilizer ℂ i.rep)
    (x : I) (nx : ¬ IsTensorInvertible x.rep)
    (χ : I → R) (inj : Function.Injective χ) :
    (Finset.univ.filter fun i => PointedRow (χ i)).card + 1 = (S).card := by
  have unit : (U) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(P).unit⟩
  have nz : ((S).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_,unit⟩).ne'
  have split (i : I) :
      (∑ j ∈ S, χ i (of j.rep)) / dualCodegree (χ i) =
        ((S).card : ℂ) * (1 / dualCodegree (χ i)) - (if PointedRow (χ i) then 1 else 0) := by
    split_ifs with hi
    · rw [hi.sum_zero x nx,hi.codegree,zero_div,← mul_div_assoc,mul_one,div_self nz,sub_self]
    have one : ∀ j ∈ S, χ i (of j.rep) = 1 := fun j hj => by
      by_contra ne
      exact hi (pointedRow_of_not_trivial fix _ (Finset.mem_filter.mp hj).2 ne)
    rw [Finset.sum_congr rfl one,Finset.sum_const,nsmul_eq_mul,mul_one,sub_zero,← mul_div_assoc,mul_one]
  have eq : (∑ i, (∑ j ∈ S, χ i (of j.rep)) / dualCodegree (χ i)) = 1 := by
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [full_unit_column χ inj rfl]
    simp [unit]
  have all : ∑ i, (1 : ℂ) / dualCodegree (χ i) = 1 := by
    simpa [of_iso (fusionUnitClassRepIso ℂ)] using full_unit_column χ inj rfl U
  simp_rw [split] at eq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, all,mul_one,← Finset.sum_filter] at eq
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at eq
  exact_mod_cast (show _ + (1 : ℂ) = ((S).card : ℂ) from (add_comm _ _).trans (sub_eq_iff_eq_add.mp eq).symm)

end CatLib.Codegree
