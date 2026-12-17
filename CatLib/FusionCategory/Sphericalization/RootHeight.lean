/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:10:51 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PivotalHeight
public import CatLib.FusionCategory.Sphericalization.RootBound

/-! # Pivotal heights along the root tower -/

@[expose] public section
noncomputable section
namespace CatLib.RootCover
open CategoryTheory MonoidalCategory
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Simple classes in the root cover are indexed by the base classes and the phases. -/
instance simpleFintype (N : ℕ) [NeZero N] : Fintype (SimpleClass (Cover C N)) :=
  letI : Finite (SimpleClass (Cover C N)) := Finite.of_equiv _ (simpleEquiv C N)
  Fintype.ofFinite _

/-- The canonical pivot on the root cover has slope order exactly `N`. -/
theorem canonical_order (N : ℕ) [NeZero N] :
    slopeOrder (pivotal C N) = N := by
  apply Nat.dvd_antisymm ((slopeOrder_dvd_iff _ _).mpr (canonical_bound C N))
  let m := slopeOrder (pivotal C N)
  have hm := (slopeOrder_dvd_iff (pivotal C N) m).mp dvd_rfl
  let U := 𝟙_ C
  let : Simple U := FusionCategory.simpleUnit ℂ
  have hz := Complex.isPrimitiveRoot_exp (2*N) NeZero.out
  let a := rootsOfUnity.mkOfPowEq _ hz.pow_eq_one
  have h := ratio_pow (pivotal C N) m hm (uniform a U)
  let : Simple (uniform a U).obj := inferInstanceAs (Simple U)
  rw [ratio_of_component (pivotal C N) (uniform a U) _ a.val.ne_zero (uniform_component a U), inv_pow, inv_eq_one,
    ← pow_mul] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hz.dvd_of_pow_eq_one _ h)

/-- Every pivot on the `2^r`-root cover kills the slope only at multiples
of `2^r` if the base has no pivot. The tautological pivot attains the bound. -/
theorem height (h : ¬ Nonempty (PivotalStructure C)) (r : ℕ) :
    pivotalHeight (Cover C (2 ^ r)) = r := by
  apply le_antisymm ((pivotalHeight_le_iff _ r).mpr
    ⟨pivotal C _, canonical_bound C _⟩)
  by_contra! lt
  obtain ⟨s,hs⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt (lt.trans_le le_top))
  obtain ⟨p,hp⟩ := (pivotalHeight_le_iff _ s).mp hs.ge
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (lower_bound h p _ hp)
  exact lt.not_ge (hs ▸ (Nat.cast_le.mpr le : (r : ℕ∞) ≤ s))

theorem rank_pow (r : ℕ) : Nat.card (SimpleClass (Cover C (2 ^ r))) =
    2 ^ (r+1) * Nat.card (SimpleClass C) := by rw [rank, pow_succ']

end CatLib.RootCover
