/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:30:59 +08:00
-/
module

public import CatLib.Modular.WZW.SecondLayer

/-! # Weyl character arithmetic for the second layer

An isolated outer label has zero Weyl row. The two formal Weyl
characters belonging to a reflected pair cancel at every interior
evaluation point. These assertions are about the formal characters;
they do not presume character formulas for the surviving simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (t : DynkinType) (k : ℕ)
local notation "A" => Weight t (k+2)

theorem shiftedRow_shiftWeight (a : Fin t.rank → ℕ) :
    t.shiftedRow k (t.shiftWeight a) = t.character k a := by
  let P := t.rootPairing ℝ
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  have hi (w : Weyl P) : sign P w⁻¹ = sign P w := by
    apply mul_right_cancel₀ (show sign P w ≠ 0 from (Group.isUnit w).map (sign P) |>.ne_zero)
    rw [← map_mul, inv_mul_cancel, map_one, sign_sq]
  have inv := levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun (_ : t.WeylGroup) _ => rfl) (fun w x y => F.invariant w x y)
  funext b
  let z := t.shiftWeight a
  have e : evalWeight F.form κ b.shifted (t.translatedSum 0 z) =
      kernel B (sign P) (q z) (q b.shifted) := by
    rw [translatedSum, map_sum, kernel]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [evalWeight, Finsupp.linearCombination_single, zero_add, smul_eq_mul]
    change _ * Complex.exp ((F.form b.shifted (w.val z) / κ : ℝ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = _
    rw [F.symmetric.eq]
    rfl
  rw [shiftedRow, e, kernel_symmetric B (sign P) inv
    (levelBicharacter_symmetric F.form F.symmetric F.lattice κ) hi]
  rfl

/-- The non-singular outer label in a linked pair has the negative of
the inner Weyl row. -/
theorem character_second_pair (a : Weight t k) (b : A)
    (ha : t.level a.val = k) (he : b.val = a.val + t.adjointLabel) :
    t.character k b.val = -t.character k a.val := by
  have hb : t.level b.val = k+2 := by rw [he,t.level_add,t.level_adjointLabel,ha]
  let c : A := ⟨a.val,a.property.trans (by omega)⟩
  have hf : t.secondFold k b = a.shifted := by
    have e := (t.secondFold_eq_iff k b c).mpr (Or.inr (Or.inl ⟨ha,he⟩))
    rw [e, secondFold, ite_eq_right (show t.level c.val ≠ k+2 by
      change t.level a.val ≠ k+2; omega)]
    rfl
  have hr : t.affineRelated k t.topReflection a.val b.val := by
    have h := t.secondFold_period k b hb
    rw [hf] at h
    exact h
  rw [t.character_affine k _ _ _ hr, t.topReflection_sign, neg_one_smul, neg_neg]

theorem character_second_isolated (ht : ∀ i, t.adjointLabel i ≤ 1)
    (a : A) (ha : t.level a.val = k+2) (hs : ¬ t.adjointLabel ≤ a.val) :
    t.character k a.val = 0 := by
  rcases t.affine_reduce k a.val with ⟨w,b,h⟩|⟨w,h,hsgn⟩
  · let c : A := ⟨b.val,b.property.trans (by omega)⟩
    have e := t.second_layer_isolated k ht a c ha hs w h
    have he : a.val = b.val := congrArg Subtype.val e
    rw [he] at ha
    have := b.property
    omega
  · exact t.character_wall k _ _ h hsgn

/-- An exact formal two-term Weyl sum has identically zero evaluations
on the interior. -/
theorem sum_second_pair {X : t.Representations k} {J : Type} [Fintype J]
    (p : QuantumGroup.Lusztig.WeightBasis (t.quantumDatum k) X J)
    (a : Weight t k) (b : A) (ha : t.level a.val = k) (he : b.val = a.val + t.adjointLabel)
    (h : (∑ i, t.translatedSum (t.dynkinCoordinates.symm (p.degree i))
        (Weight.vacuum t k).shifted) =
      t.translatedSum 0 a.shifted + t.translatedSum 0 b.shifted) (c : Weight t k) :
    ∑ i, t.phase k c (t.dynkinCoordinates.symm (p.degree i)) = 0 := by
  have e : (∑ i, t.phase k c (t.dynkinCoordinates.symm (p.degree i))) =
      t.shiftedRow k a.shifted c + t.shiftedRow k b.shifted c := by
    rw [shiftedRow, shiftedRow, ← add_div, ← mul_add,
      eq_div_iff (t.normalizedS_vacuum_ne_zero k c), Finset.sum_mul]
    simp_rw [← t.eval_translatedSum k _ (Weight.vacuum t k) c]
    rw [← Finset.mul_sum, ← map_sum, h, map_add]
  rw [e, ← t.shiftWeight_val k a, ← t.shiftWeight_val (k+2) b, t.shiftedRow_shiftWeight,
    t.shiftedRow_shiftWeight, t.character_second_pair k a b ha he, Pi.neg_apply, add_neg_cancel]

end CatLib.WZW.DynkinType
