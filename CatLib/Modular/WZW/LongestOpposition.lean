/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:17:16 +08:00
-/
module

public import CatLib.Modular.WZW.EdgeGeometry

/-! # Opposition permutes the simple nodes up to sign

The coroot height at the preimage of a negative simple root is one,
by the longest element's action on the Weyl vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing LieTheory LieTheory.WeylWord
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)
local notation "P" => t.rootPairing ℝ
local notation "B" => t.base ℝ

theorem coroot_height [Fintype (t.realisation ℝ).idx] (r : (t.realisation ℝ).idx) :
    (P).coroot' r (LieTheory.weylVector (P) (B)) = ((B).flip.height r : ℝ) := by
  obtain ⟨f, -, -, hf⟩ := (B).flip.exists_root_eq_sum_int r
  change (P).toLinearMap (LieTheory.weylVector (P) (B)) ((P).flip.root r) = _
  rw [hf, map_sum, (B).flip.height_eq_sum hf, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_zsmul]
  change f j • (P).coroot' j (LieTheory.weylVector (P) (B)) = _
  rw [coroot_weylVector (P) (B) hj, zsmul_eq_mul, mul_one]

theorem longest_opposition (i : Fin t.rank) :
    ∃ j : Fin t.rank, t.nodeImage (t.wordEval t.longestWord) j =
      (P).reflectionPerm (t.simpleIndex ℝ i) (t.simpleIndex ℝ i) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  let w := t.weylEquiv.symm t.longest
  let s := t.simpleIndex ℝ i
  let r := (P).reflectionPerm s s
  have he := back_coroot w r (LieTheory.weylVector (P) (B))
  rw [show w • LieTheory.weylVector (P) (B) = _ from t.longest_smul_weylVector, map_neg,
    show (P).coroot' r _ = _ from neg_coroot («P» := P) _ s, coroot_weylVector (P) (B) s.property,
    neg_neg, t.coroot_height] at he
  have hm : (P).weylGroupToPerm w⁻¹ r ∈ (B).flip.support :=
    (B).flip.height_eq_one_iff.mp (by exact_mod_cast he)
  obtain ⟨j,hj⟩ := (t.simpleIndex ℝ).surjective ⟨_,hm⟩
  refine ⟨j, ?_⟩
  rw [nodeImage, longestWord_eval, hj]
  change (P).weylGroupToPerm w ((P).weylGroupToPerm w⁻¹ r) = r
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

end CatLib.WZW.DynkinType
