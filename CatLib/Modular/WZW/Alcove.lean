/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:41:29 +08:00
-/
module

public import CatLib.Modular.WZW.HighestRoot

/-! # The shift by ρ identifies WZW labels with regular orbits

The point associated to `a` has Dynkin coordinates `aᵢ + 1`. The open
simple walls detect positivity of the coordinates. The remaining wall
tests the comark sum against `k + h∨`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open LieTheory.Affine
open scoped Classical
variable {t : DynkinType} {k : ℕ}

/-- Translation by the Weyl vector in integral coordinates. -/
def Weight.shifted (a : Weight t k) : t.levelForm.lattice :=
  t.dynkinCoordinates.symm (fun i => (a.val i : ℤ) + 1)

@[simp] theorem Weight.coordinates_shifted (a : Weight t k) (i : Fin t.rank) :
    t.dynkinCoordinates a.shifted i = (a.val i : ℤ) + 1 :=
  congrFun (t.dynkinCoordinates.apply_symm_apply _) i

theorem Weight.shifted_injective : Function.Injective (Weight.shifted (t := t) (k := k)) := by
  intro a b h
  apply Subtype.ext
  funext i
  have e := congrArg (fun y => t.dynkinCoordinates y i) h
  simpa using e

namespace DynkinType
variable (t : DynkinType) (k : ℕ)

/-- Shifted level. -/
abbrev shiftedLevel := k + t.dualCoxeter

theorem shiftedLevel_pos : 0 < t.shiftedLevel k := Nat.add_pos_right k t.dualCoxeter_pos

/-- The shifted open alcove tested in the coweight realization. -/
abbrev OpenAlcove := Interior (t.rootPairing ℝ) (t.base ℝ) t.levelForm.lattice (t.shiftedLevel k)

theorem simple_pos_iff (x : t.levelForm.lattice) (i : Fin t.rank) :
    0 < (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) x ↔ 0 < t.dynkinCoordinates x i := by
  have h : 0 < (t.corootScale i : ℝ) := by exact_mod_cast t.corootScale_pos i
  rw [← mul_pos_iff_of_pos_left h]
  change 0 < (↑(t.lacing / t.d i) : ℝ) * _ ↔ _
  rw [← levelForm_simple, t.levelForm.symmetric.eq, ← dynkinCoordinates_apply]
  simp

theorem interior_iff (x : t.levelForm.lattice) :
    (t.shiftedLevel k : ℝ)⁻¹ • (x : Fin t.rank → ℝ) ∈
      (t.rootPairing ℝ).fundamentalAlcove (t.base ℝ) ↔
      (∀ i, 0 < t.dynkinCoordinates x i) ∧
        (t.rootPairing ℝ).root' (t.base ℝ).highestRoot x < (t.shiftedLevel k : ℝ) := by
  have hp : 0 < (t.shiftedLevel k : ℝ) := by exact_mod_cast t.shiftedLevel_pos k
  rw [RootPairing.mem_fundamentalAlcove, map_smul, smul_eq_mul,
    inv_mul_lt_iff₀ hp, mul_one]
  apply and_congr_left
  intro _
  constructor
  · intro h i
    let j := t.simpleIndex ℝ i
    have e := h j j.property
    rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hp)] at e
    exact (t.simple_pos_iff x i).mp e
  · intro h j hj
    obtain ⟨i,hi⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr hp)]
    simpa only [hi] using (t.simple_pos_iff x i).mpr (h i)

theorem shifted_mem_iff (a : Fin t.rank → ℕ) (x : t.levelForm.lattice)
    (hx : ∀ i, t.dynkinCoordinates x i = (a i : ℤ) + 1) :
    (t.shiftedLevel k : ℝ)⁻¹ • (x : Fin t.rank → ℝ) ∈
      (t.rootPairing ℝ).fundamentalAlcove (t.base ℝ) ↔ t.level a ≤ k := by
  rw [t.interior_iff, and_iff_right (by intro i; rw [hx]; omega), t.highestRoot_apply, t.level_le_iff_shifted]
  simp only [← t.dynkinCoordinates_apply, hx, Int.cast_add, Int.cast_natCast, Int.cast_one]
  unfold shiftedLevel level
  norm_cast

/-- The alcove labels translated by `ρ` are exactly the interior points. -/
def shiftedEquiv :
    Weight t k ≃ t.OpenAlcove k :=
  Equiv.ofBijective (fun a : Weight t k =>
    ⟨a.shifted, (t.shifted_mem_iff k a.val _ a.coordinates_shifted).mpr a.property⟩) (by
      constructor
      · exact fun _ _ h => Weight.shifted_injective (congrArg Subtype.val h)
      · rintro ⟨x,hx⟩
        let a := fun i => (t.dynkinCoordinates x i - 1).toNat
        have eq (i) : t.dynkinCoordinates x i = (a i : ℤ) + 1 := by
          have := ((t.interior_iff k x).mp hx).1 i
          unfold a
          omega
        refine ⟨⟨a,(t.shifted_mem_iff k a x eq).mp hx⟩, Subtype.ext ?_⟩
        apply t.dynkinCoordinates.injective
        funext i
        exact (Weight.coordinates_shifted _ i).trans (eq i).symm)

@[simp] theorem shiftedEquiv_val (a : Weight t k) : (t.shiftedEquiv k a).val = a.shifted :=
  rfl

end DynkinType
end CatLib.WZW
