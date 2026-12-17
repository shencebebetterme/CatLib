/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:40:24 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology
public import CatLib.GroupTheory.RootableUnits
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Finite-order representatives in third cohomology

For a finite group `G`, multiply the pentagon over the last variable.
This gives an explicit trivialization of `ω^|G|`. Extracting roots of
the resulting two-cochain makes every value of the new associator a
`|G|`-th root of unity. No assumption on the characteristic is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}

/-- Dividing a cocycle by a coboundary preserves the pentagon. -/
theorem IsAssociatorCocycle.div_coboundary (h : IsAssociatorCocycle ω) (j : G → G → A) :
    IsAssociatorCocycle (fun a b c => ω a b c / associatorCoboundary j a b c) := by
  intro a b c d
  simp only [div_mul_div_comm, h a b c d, associatorCoboundary_isCocycle j a b c d]

variable [Fintype G]

/-- A primitive of `ω^|G|` is the two-cochain `J(a,b) = (∏ t, ω(a,b,t))⁻¹`. -/
theorem IsAssociatorCocycle.pow_card (h : IsAssociatorCocycle ω) (a b c : G) :
    ω a b c ^ Fintype.card G =
      associatorCoboundary (fun x y => (∏ t, ω x y t)⁻¹) a b c := by
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl (fun d _ => h a b c d)
  have reindex : ∏ d, ω a b (c * d) = ∏ d, ω a b d :=
    Equiv.prod_comp (Equiv.mulLeft c) (ω a b)
  rw [Finset.prod_mul_distrib, reindex, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ] at e
  unfold associatorCoboundary
  rw [← mul_inv, ← mul_inv, inv_div_inv, e, mul_assoc,
    mul_comm (∏ x, ω a (b * c) x), mul_div_cancel_right]

/-- A divisible coefficient group permits a gauge `ω = η δj` with
`η(a,b,c)^|G| = 1` for all triples. -/
theorem IsAssociatorCocycle.exists_torsion_representative [RootableBy A ℕ]
    (h : IsAssociatorCocycle ω) :
    ∃ η, IsAssociatorCocycle η ∧ AssociatorCohomologous ω η ∧
      ∀ a b c, η a b c ^ Fintype.card G = 1 := by
  choose j hj using fun a b => RootableBy.surjective_pow A ℕ
    (Fintype.card_pos (α := G)).ne' ((∏ t, ω a b t)⁻¹)
  refine ⟨_, h.div_coboundary j, ⟨j, fun a b c => (div_mul_cancel _ _).symm⟩, ?_⟩
  intro a b c
  rw [div_pow, h.pow_card]
  simp only [associatorCoboundary, div_pow, mul_pow, hj, div_self']

universe u
variable (G k : Type u) [Group G] [Finite G] [Field k] [IsAlgClosed k]

/-- For finite `G` and algebraically closed `k`, Mathlib's `H³(G,kˣ)` is
finite. The proof exhibits a cover by functions `G³ → μ_|G|(k)`. -/
theorem finite_associator_cohomology :
    Finite (groupCohomology (trivialAssociatorCoefficients G kˣ) 3) := by
  let := Fintype.ofFinite G
  let := rootableByUnitsOfIsAlgClosed k
  let U := rootsOfUnity (Fintype.card G) k
  let val (t : G → G → G → U) (a b c : G) : kˣ := t a b c
  let T := {t : G → G → G → U // IsAssociatorCocycle (val t)}
  apply Finite.of_surjective (fun t : T => t.property.cohomologyClass)
  intro ξ
  obtain ⟨ω,h,rfl⟩ := exists_associatorCocycle_of_class ξ
  obtain ⟨η,he,gauge,tor⟩ := h.exists_torsion_representative
  let t (a b c : G) : U := ⟨η a b c, tor a b c⟩
  exact ⟨⟨t, he⟩, ((h.cohomologyClass_eq_iff he).mpr gauge).symm⟩

end CatLib
