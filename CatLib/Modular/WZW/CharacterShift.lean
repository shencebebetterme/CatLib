/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:57:21 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeFusion
public import CatLib.Modular.WZW.CharacterSupport
public import CatLib.Modular.WZW.WallCharacter

/-! # Translating a character row by the weights of a simple module

The character of the simple need not be known in Weyl form. Its
weight sum translates the row by each weight with its multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType LieTheory.Affine QuantumGroup.Lusztig WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem Weight.actualCharacter_mul_basis {t : DynkinType} {k : ℕ} (a b : Weight t k) :
    letI := a.alcoveFintype
    a.actualCharacter * t.characterBasis k b =
      ∑ i, t.shiftedRow k (t.dynkinCoordinates.symm (a.alcoveModule.p.degree i) + b.shifted) := by
  let := a.alcoveFintype
  funext c
  rw [Pi.mul_apply, t.characterBasis_apply, Weight.actualCharacter,t.character_alcove,
    ← mul_div_assoc,Finset.sum_mul,Finset.sum_apply]
  simp_rw [← t.eval_translatedSum k _ b c]
  rw [← Finset.mul_sum, ← map_sum,
    t.character_alternant k a.alcoveModule a.alcoveModule_integral b.shifted]
  simp only [DynkinType.shiftedRow, map_sum, Finset.mul_sum, Finset.sum_div]

namespace DynkinType
variable (t : DynkinType) (k : ℕ)
local notation "P" => t.rootPairing ℝ

/-- Translation by a weight of signed level at most one does not
cross the first affine wall. -/
theorem shiftedRow_bound (a : Weight t k) (d : Fin t.rank → ℤ) (hd : t.signedLevel d ≤ 1) :
    (P).root' (t.base ℝ).highestRoot (t.dynkinCoordinates.symm d + a.shifted :
        t.levelForm.lattice) ≤ (t.shiftedLevel k : ℝ) := by
  have hl : (P).root' (t.base ℝ).highestRoot (t.dynkinCoordinates.symm d) ≤ 1 := by
    rw [t.highestRoot_apply]
    simp only [← t.dynkinCoordinates_apply,Equiv.apply_symm_apply]
    change (∑ i, d i * (t.comark i : ℤ)) ≤ 1 at hd
    simp_rw [mul_comm (d _)] at hd
    exact_mod_cast hd
  rw [Submodule.coe_add,map_add]
  change _ + (P).root' (t.base ℝ).highestRoot (t.shiftWeight a.val) ≤ _
  rw [t.highestRoot_shiftWeight, shiftedLevel,dualCoxeter]
  have h : (t.level a.val : ℝ) ≤ k := by exact_mod_cast a.property
  push_cast
  linarith

/-- A simple reflection changes the sign of the evaluated alternant. -/
theorem shiftedRow_reflect (z : t.levelForm.lattice) (i : Fin t.rank) :
    t.shiftedRow k (t.onLattice (t.weylEquiv (t.wordEval [i])) z) = -t.shiftedRow k z := by
  let s : t.WeylGroup := ⟨(P).coreflection (t.simpleIndex ℝ i),
    Subgroup.subset_closure (Set.mem_range_self _)⟩
  have hs : t.weylEquiv (t.wordEval [i]) = s := by
    rw [wordEval_singleton,simpleWeyl]
    exact Subtype.ext (t.weylEquiv_reflection _)
  have h := t.translatedSum_onLattice s z
  rw [show sign (P) s = -1 from sign_reflection (P) (t.simpleIndex ℝ i),neg_one_smul] at h
  funext b
  rw [hs,Pi.neg_apply,shiftedRow,shiftedRow,h,map_neg,mul_neg,neg_div,neg_neg]

end DynkinType
end CatLib.WZW
