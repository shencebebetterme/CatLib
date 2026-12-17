/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:58:01 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeCharacter

/-! # Separation from the vacuum through twice the level

A nonzero coroot translation has pairing of absolute value at least two
with some root. The two shifted dominant weights must therefore have total
unshifted level at least `2k+2` if they are distinct and affine conjugate.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)
local notation "P" => t.rootPairing ℝ
local notation "B" => t.base ℝ
local notation "V" => Fin t.rank → ℝ

theorem root_shift_bound (a : Fin t.rank → ℕ) (i : (t.realisation ℝ).idx) :
    |(P).root' i (t.shiftWeight a)| ≤ (t.level a : ℝ) + ∑ j, (t.comark j : ℝ) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have he : (P).root' (B).highestRoot (t.shiftWeight a) =
      (t.level a : ℝ) + ∑ j, (t.comark j : ℝ) := by
    rw [t.highestRoot_apply]
    simp only [← t.dynkinCoordinates_apply, shiftWeight, Equiv.apply_symm_apply,
      Int.cast_add, Int.cast_natCast, Int.cast_one, mul_add, mul_one, Finset.sum_add_distrib,
      level, Nat.cast_sum, Nat.cast_mul]
  have hd : ∀ j ∈ (B).support, 0 ≤ (P).root' j (t.shiftWeight a) := by
    intro j hj
    obtain ⟨m,hm⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
    have h := (t.simple_pos_iff (t.shiftWeight a) m).mpr (by
      rw [shiftWeight, Equiv.apply_symm_apply]
      omega)
    simpa only [hm] using h.le
  let := (P).indexNeg
  have h₁ := (root'_le_root'_highestRoot hd i).trans_eq he
  have h₂ := (root'_le_root'_highestRoot hd (-i)).trans_eq he
  simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

theorem affineRelated_of_total_level {a b : Fin t.rank → ℕ} (w : t.WeylGroup)
    (h : t.affineRelated k w a b) (hab : t.level a + t.level b ≤ 2*k + 1) : a = b := by
  have hp : 0 < (t.shiftedLevel k : ℝ) := by exact_mod_cast t.shiftedLevel_pos k
  let z := (t.shiftedLevel k : ℝ)⁻¹ • ((t.shiftWeight a : V) - w.val (t.shiftWeight b))
  have hz : z = 0 := by
    refine (P).eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two h fun i => ?_
    obtain ⟨j,hj⟩ := (P).exists_root'_apply_eq_of_mem_closure_range_coreflection w.property i
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp,
      map_sub, hj]
    refine (abs_sub _ _).trans_lt ((add_le_add (t.root_shift_bound a i)
      (t.root_shift_bound b j)).trans_lt ?_)
    have hh : (t.level a : ℝ) + t.level b ≤ 2*k+1 := by exact_mod_cast hab
    unfold shiftedLevel dualCoxeter
    push_cast
    linarith
  have e : w.val (t.shiftWeight b) = (t.shiftWeight a : V) :=
    (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (inv_ne_zero hp.ne'))).symm
  have he := t.dominant_unique (t.shiftWeight b) (t.shiftWeight a) w e
    (by intro i; simp [shiftWeight]; omega) (by intro i; simp [shiftWeight]; omega)
  funext i
  simpa [shiftWeight] using congrArg (fun x => t.dynkinCoordinates x i) he

/-- No other highest label in a tensor product of two alcove modules
can belong to the vacuum affine orbit. -/
theorem affineRelated_vacuum {a : Fin t.rank → ℕ} (w : t.WeylGroup)
    (h : t.affineRelated k w a 0) (ha : t.level a ≤ 2*k) : a = 0 := by
  apply t.affineRelated_of_total_level k w h
  rw [show t.level 0 = 0 by simp [level]]
  omega

end CatLib.WZW.DynkinType
