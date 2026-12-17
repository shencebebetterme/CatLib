/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:42 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointLabel
public import CatLib.Modular.WZW.WallCharacter

/-! # Folding the layer immediately beyond the first affine wall

At level `k+2` the affine reflection subtracts just one highest root.
The resulting shifted point need not be strictly dominant, so this
operation stays in the weight lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine RootPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank
local notation "P" => t.rootPairing ℝ
local notation "θ" => t.highestIndex
local notation "L" => t.levelForm.lattice

/-- The finite linear part of the affine reflection in the top wall. -/
def topReflection : t.WeylGroup :=
  ⟨(P).coreflection (θ),Subgroup.subset_closure (Set.mem_range_self _)⟩

theorem topReflection_sign : sign (P) t.topReflection = -1 :=
  sign_reflection (P) (θ)

/-- Reflect a shifted label at level `k+2`; leave all lower levels in place. -/
def secondFold (a : Weight t (k+2)) : L :=
  if t.level a.val = k+2 then a.shifted - t.adjointPoint else a.shifted

theorem secondFold_coord (a : Weight t (k+2)) (i : I) :
    t.dynkinCoordinates (t.secondFold k a) i =
      (a.val i : ℤ) + 1 - if t.level a.val = k+2 then (t.adjointLabel i : ℤ) else 0 := by
  unfold secondFold
  split
  · rw [eq_sub_iff_add_eq, ← t.adjointPoint_coord, ← Pi.add_apply, ← t.coordinates_add,
      sub_add_cancel, Weight.coordinates_shifted]
  · rw [sub_zero, Weight.coordinates_shifted]

theorem secondFold_dominant (ht : ∀ i, t.adjointLabel i ≤ 1)
    (a : Weight t (k+2)) (i : I) : 0 ≤ t.dynkinCoordinates (t.secondFold k a) i := by
  rw [t.secondFold_coord]
  have := ht i
  split <;> omega

theorem second_level (a : Weight t (k+2)) (ha : t.level a.val = k+2) :
    (P).root' (θ) a.shifted = (t.shiftedLevel k : ℝ) + 1 := by
  change (P).root' (θ) (t.shiftWeight a.val) = _
  rw [t.highestRoot_shiftWeight, ha, shiftedLevel, dualCoxeter]
  push_cast
  ring

theorem secondFold_level (a : Weight t (k+2)) (ha : t.level a.val = k+2) :
    (P).root' (θ) (t.secondFold k a) = (t.shiftedLevel k : ℝ) - 1 := by
  rw [secondFold, ite_eq_left ha, Submodule.coe_sub, map_sub, t.second_level k a ha,
    t.adjointPoint_level]
  ring

theorem secondFold_bound (a : Weight t (k+2)) :
    (P).root' (θ) (t.secondFold k a) ≤ (t.shiftedLevel k : ℝ) := by
  by_cases ha : t.level a.val = k+2
  · rw [t.secondFold_level k a ha]
    exact sub_le_self _ zero_le_one
  rw [secondFold, ite_eq_right ha]
  change (P).root' (θ) (t.shiftWeight a.val) ≤ _
  rw [t.highestRoot_shiftWeight, shiftedLevel, dualCoxeter]
  have h : (t.level a.val : ℝ) ≤ k+1 := by
    exact_mod_cast (show t.level a.val ≤ k+1 from Nat.le_of_lt_succ (lt_of_le_of_ne a.property ha))
  push_cast
  linarith

theorem secondFold_period (a : Weight t (k+2)) (ha : t.level a.val = k+2) :
    (t.shiftedLevel k : ℝ)⁻¹ • ((t.secondFold k a).val - t.topReflection.val a.shifted) ∈
      (P).corootSpan ℤ := by
  rw [secondFold, ite_eq_left ha, Submodule.coe_sub]
  change (t.shiftedLevel k : ℝ)⁻¹ • (a.shifted.val - (P).coroot (θ) -
    (P).coreflection (θ) a.shifted) ∈ (P).corootSpan ℤ
  rw [coreflection_apply, t.second_level k a ha, sub_sub_sub_cancel_left, add_smul,
    one_smul, add_sub_cancel_right, inv_smul_smul₀ (show (t.shiftedLevel k : ℝ) ≠ 0 by
      exact_mod_cast (t.shiftedLevel_pos k).ne')]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem secondFold_mod (a : Weight t (k+2)) :
    letI := t.levelForm.quotientAction (t.shiftedLevel k)
    let q : (L) → t.LevelGroup k := Submodule.Quotient.mk
    ∃ w : t.WeylGroup, q (t.secondFold k a) = w • q (t.shiftWeight a.val) := by
  let := t.levelForm.quotientAction (t.shiftedLevel k)
  by_cases ha : t.level a.val = k+2
  · exact ⟨t.topReflection,(t.levelForm.period (t.base ℝ) _ _ (t.onLattice t.topReflection a.shifted)).mpr
      (t.secondFold_period k a ha)⟩
  · refine ⟨1,?_⟩
    rw [one_smul, secondFold, ite_eq_right ha]
    rfl

end CatLib.WZW.DynkinType
