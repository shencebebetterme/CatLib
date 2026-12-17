/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:41:07 +08:00
-/
module

public import CatLib.Modular.WZW.Comarks
import Mathlib.Algebra.BigOperators.Pi

/-! # Identifying the highest coroot with the WZW comarks

The coroot lattice has no nonzero minuscule coweight. Accordingly the
highest root evaluates to at least two on a nonzero dominant coroot
lattice vector. If that vector has squared length two, and all coroots
have squared length at least two, the squared norm of its difference
from the highest root's coroot is nonpositive. This characterizes the
comarks uniformly in all nine families.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open RootPairing

namespace LevelForm

variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
  {P : RootPairing ι ℝ M V} [P.IsCrystallographic] [P.IsReduced] [Finite ι] (b : P.Base)
  (F : LevelForm P)

/-- The lower bound on squared coroot lengths can be verified on the base. -/
theorem le_coroot_norm {c : ℝ}
    (hs : ∀ j ∈ b.support, c ≤ F.form (P.coroot j) (P.coroot j)) (i : ι) :
    c ≤ F.form (P.coroot i) (P.coroot i) := by
  have step (j k : ι) (h : c ≤ F.form (P.coroot j) (P.coroot j)) :
      c ≤ F.form (P.coroot (P.reflectionPerm k j)) (P.coroot (P.reflectionPerm k j)) := by
    rw [P.coroot_reflectionPerm]
    exact h.trans_eq (F.isOrthogonal_reflection k _ _).symm
  exact b.induction_reflect i (fun j => step j j) hs (fun j k h _ => step j k h)

variable [P.IsIrreducible] [Nonempty ι]

/-- A dominant coroot lattice point of squared norm two is the coroot
of the highest root when simple coroots have squared norm at least two. -/
theorem coroot_highestRoot_eq_of_norm_two
    (pos : ∀ x, x ≠ 0 → 0 < F.form x x)
    (hs : ∀ j ∈ b.support, 2 ≤ F.form (P.coroot j) (P.coroot j))
    {v : V} (hv : v ∈ P.corootSpan ℤ) (dom : ∀ j ∈ b.support, 0 ≤ P.root' j v)
    (norm : F.form v v = 2) : P.coroot b.highestRoot = v := by
  let i := b.highestRoot
  have bound : 2 ≤ P.root' i v := by
    by_contra! h
    have e : v = 0 := by
      refine P.eq_zero_of_mem_corootSpan_of_forall_abs_root'_lt_two hv fun j => ?_
      let := P.indexNeg
      have a := (root'_le_root'_highestRoot dom j).trans_lt h
      have a' := (root'_le_root'_highestRoot dom (-j)).trans_lt h
      simp only [root', root_neg_index, map_neg, LinearMap.neg_apply] at a'
      exact abs_lt.mpr ⟨neg_lt.mp a', a⟩
    simp [e] at norm
  have h := F.invariant ⟨P.coreflection i, Subgroup.subset_closure
    (Set.mem_range_self i)⟩ v (P.coroot i)
  change F.form (P.coreflection i v) (P.coreflection i (P.coroot i)) = _ at h
  rw [P.coreflection_apply_self, P.coreflection_apply, map_neg, LinearMap.map_sub₂,
    LinearMap.map_smul₂, smul_eq_mul] at h
  have low := F.le_coroot_norm b hs i
  by_contra he
  have hi := pos (P.coroot i - v) (sub_ne_zero.mpr he)
  rw [map_sub, LinearMap.map_sub₂, LinearMap.map_sub₂, norm,
    F.symmetric.eq (P.coroot i) v] at hi
  linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ F.form (P.coroot i) (P.coroot i)
    by linarith), low, h, hi]

end LevelForm

namespace DynkinType
variable (t : DynkinType)

/-- The highest root index, specialized to the canonical base. -/
abbrev highestIndex := (t.base ℝ).highestRoot

private abbrev c : Fin t.rank → ℝ := fun i => t.comark i

private theorem expand_c :
    t.c = ∑ i, (t.comark i : ℝ) • (t.rootPairing ℝ).coroot (t.simpleIndex ℝ i) := by
  simp only [t.simple_coroot]
  exact pi_eq_sum_univ' t.c

private theorem c_mem : t.c ∈ (t.rootPairing ℝ).corootSpan ℤ := by
  rw [t.expand_c]
  apply Submodule.sum_mem
  intro i _
  rw [Nat.cast_smul_eq_nsmul]
  exact nsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _

private theorem eval_c (i : Fin t.rank) :
    (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) t.c = (t.comarkPairing i : ℝ) := by
  rw [t.expand_c, map_sum]
  simp only [map_smul, smul_eq_mul, root'_coroot_eq_pairing, t.simple_pairing_real,
    comarkPairing, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem norm_c : t.levelForm.form t.c t.c = 2 := by
  nth_rw 1 [t.expand_c]
  rw [map_sum, LinearMap.sum_apply]
  simp only [t.simple_coroot, LinearMap.map_smul₂, smul_eq_mul, t.levelForm_simple, t.eval_c,
    ← mul_assoc]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, corootScale]
    using congrArg (fun z : ℤ => (z : ℝ)) t.comark_norm

/-- The tabulated comarks are exactly the simple coroot coordinates of
the coroot of the highest long root. -/
theorem coroot_highestRoot :
    (t.rootPairing ℝ).coroot (t.base ℝ).highestRoot = fun i => (t.comark i : ℝ) := by
  refine t.levelForm.coroot_highestRoot_eq_of_norm_two (t.base ℝ) t.levelForm_pos ?_
    t.c_mem ?_ t.norm_c
  · intro j hj
    obtain ⟨i, h⟩ := (t.simpleIndex ℝ).surjective ⟨j, hj⟩
    have e : (t.simpleIndex ℝ i).val = j := congrArg Subtype.val h
    rw [← e, t.simple_coroot, t.levelForm_entry, t.cartan_diag, Int.cast_ofNat]
    have hpos : 1 ≤ (t.corootScale i : ℝ) := by
      exact_mod_cast (show 1 ≤ t.corootScale i from t.corootScale_pos i)
    linarith
  · intro j hj
    obtain ⟨i, h⟩ := (t.simpleIndex ℝ).surjective ⟨j, hj⟩
    have e : (t.simpleIndex ℝ i).val = j := congrArg Subtype.val h
    change 0 ≤ (t.rootPairing ℝ).root' j t.c
    rw [← e, t.eval_c]
    exact_mod_cast t.comarkPairing_nonneg i

/-- The highest root is long in the WZW normalization. -/
theorem highestCoroot_norm :
    t.levelForm.form ((t.rootPairing ℝ).coroot (t.base ℝ).highestRoot)
      ((t.rootPairing ℝ).coroot (t.base ℝ).highestRoot) = 2 := by
  rw [t.coroot_highestRoot]
  exact t.norm_c

/-- The level functional is the comark-weighted sum of Dynkin coordinates. -/
theorem highestRoot_apply (x : Fin t.rank → ℝ) :
    (t.rootPairing ℝ).root' (t.base ℝ).highestRoot x =
      ∑ i, (t.comark i : ℝ) * t.levelForm.form x (Pi.single i 1) := by
  rw [t.levelForm.root_apply_of_length_two t.highestCoroot_norm, t.coroot_highestRoot]
  change t.levelForm.form x t.c = _
  rw [t.expand_c, map_sum]
  simp only [t.simple_coroot, map_smul, smul_eq_mul]

/-- Simple root coefficients of the highest long root. A short node
contributes its comark multiplied by the lacing number. -/
def mark (i : Fin t.rank) : ℕ := t.comark i * t.corootScale i

/-- The vector of marks represents the highest root in the canonical
simple-root coordinates, including types with two root lengths. -/
theorem root_highestRoot :
    (t.rootPairing ℝ).root (t.base ℝ).highestRoot = fun i => (t.mark i : ℝ) := by
  apply (LinearMap.IsPerfPair.bijective_left (t.rootPairing ℝ).toLinearMap).injective
  apply LinearMap.ext
  intro x
  rw [pi_eq_sum_univ' (fun i => (t.mark i : ℝ)), map_sum, LinearMap.sum_apply]
  refine (t.highestRoot_apply x).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [t.levelForm.symmetric.eq, t.levelForm_simple, LinearMap.map_smul₂,
    smul_eq_mul, ← t.simple_root ℝ i, mark, Nat.cast_mul, mul_assoc]
  rfl

end DynkinType
end CatLib.WZW
