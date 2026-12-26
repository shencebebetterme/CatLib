/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The double centralizer theorem for a normalised frame in a braided category.
-/
public import CatLib.TensorCategory.Pivotal.DoubleCentralizer
public import CatLib.TensorCategory.Pivotal.LeftLoop
public import CatLib.FusionCategory.SphericalCover.Braided
public import CatLib.FusionCategory.Dimension.SquaredNorm.Main

@[expose] public section
open CatLib
/-! # Centralizers in a braided normalised frame -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace SquaredNorm.IsNormalizedFrame

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable {I : Type*} {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)]
  [∀ i, ExactPairing (Y i) (X i)] {d : I → k} (h : IsNormalizedFrame X Y d)

include h

/-- The trace of the double braiding of two members of a normalised frame is symmetric. -/
theorem mul_coeff_encircle_comm (i j : I) :
    d i * endScalar k (Pivotal.encircle (X j) (Y j) (X i)) =
      d j * endScalar k (Pivotal.encircle (X i) (Y i) (X j)) := by
  have htr : ∀ a b : I,
      Pivotal.rightTrace (X a ⊗ X b) (Y b ⊗ Y a) (Pivotal.monodromy (X a) (X b)) =
        (d a * endScalar k (Pivotal.encircle (X b) (Y b) (X a))) • 𝟙 (𝟙_ C) := by
    intro a b
    rw [Pivotal.rightTrace_monodromy]
    conv_lhs => rw [(h.frame.split a).eq_smul (Pivotal.encircle (X b) (Y b) (X a))]
    rw [Pivotal.rightTrace_smul, h.rightTrace_id, smul_smul, mul_comm]
  apply h.splitUnit.smul_id_injective
  rw [← htr i j, ← htr j i]
  have hcyc := rightTrace_comp (X j ⊗ X i) (Y i ⊗ Y j) (X i ⊗ X j) (Y j ⊗ Y i)
    (β_ (X j) (X i)).hom (β_ (X i) (X j)).hom
  rw [(CatLib.TensorCategory.matesAgree_iff_twist _).mp
    (Pivotal.matesAgree_braiding (X i) (Y i) (X j) (Y j))] at hcyc
  exact hcyc

variable (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I)
  (hdual : ∀ i, Nonempty (Y i ≅ X (dual i)))

include e1 hdual in
open Classical in
/-- The sum of the scalars of the loops coloured by a closed set of members around a member
`X w`, weighted by the dimensions, is the sum of the squares of the dimensions if `X w`
centralizes the set, and zero otherwise. -/
theorem sum_mul_coeff_encircle (K : Finset I) (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K) (w : I) :
    ∑ i ∈ K, d i * endScalar k (Pivotal.encircle (X i) (Y i) (X w)) =
      if ∀ i ∈ K, CatLib.TensorCategory.Centralize (X w) (X i) then ∑ i ∈ K, d i ^ 2 else 0 := by
  split_ifs with hw
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hl : Pivotal.encircle (X i) (Y i) (X w) = d i • 𝟙 (X w) := by
      rw [Pivotal.encircle_of_monodromy_eq_id (X i) (Y i) (hw i hi), h.rightTrace_id]
      simp
    rw [hl, (h.frame.split w).coeff_smul_id, sq]
  · obtain ⟨u, hu⟩ := not_forall.mp hw
    obtain ⟨huK, hu⟩ := Classical.not_imp.mp hu
    have hkill := Pivotal.sum_smul_encircle_whiskerRight_comp_monodromy_of_finset X Y d
      h.leftTrace_id (fun i j hij => ⟨fun f g => by
        rw [h.frame.disjoint i j hij f, h.frame.disjoint i j hij g]⟩)
      (fun i => (h.frame.split i).exists_smul) (fun i => (h.frame.split i).id_ne_zero)
      one e1 dual hdual K hone hKdual hKdec (X w) u huK
    have hsum : ∑ i ∈ K, d i • Pivotal.encircle (X i) (Y i) (X w) =
        (∑ i ∈ K, d i * endScalar k (Pivotal.encircle (X i) (Y i) (X w))) • 𝟙 (X w) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul, ← (h.frame.split w).eq_smul]
    rw [hsum] at hkill
    by_contra hne
    refine hu (smul_right_injective _ hne ?_)
    simpa [CatLib.TensorCategory.Centralize, Pivotal.monodromy] using hkill

include e1 hdual in
/-- For closed sets `K` and `L` of members of a braided normalised frame, with `M = L ∩ K'` and
`N = K ∩ L'`, `dim K * dim M = dim L * dim N`. -/
theorem dimSq_mul_dimSq_centralizer (K L : Finset I)
    (hone : one ∈ K) (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hone' : one ∈ L) (hLdual : ∀ i ∈ L, dual i ∈ L)
    (hLdec : ∀ y ∈ L, ∀ z ∈ L, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ L)
    (M N : Finset I)
    (hM : ∀ w, w ∈ M ↔ w ∈ L ∧ ∀ i ∈ K, CatLib.TensorCategory.Centralize (X w) (X i))
    (hN : ∀ w, w ∈ N ↔ w ∈ K ∧ ∀ i ∈ L, CatLib.TensorCategory.Centralize (X w) (X i)) :
    (∑ i ∈ K, d i ^ 2) * ∑ w ∈ M, d w ^ 2 = (∑ i ∈ L, d i ^ 2) * ∑ w ∈ N, d w ^ 2 := by
  classical
  obtain rfl : M = L.filter fun w => ∀ i ∈ K, CatLib.TensorCategory.Centralize (X w) (X i) :=
    Finset.ext fun w => by simp [hM]
  obtain rfl : N = K.filter fun w => ∀ i ∈ L, CatLib.TensorCategory.Centralize (X w) (X i) :=
    Finset.ext fun w => by simp [hN]
  have aux : ∀ (A B : Finset I), one ∈ A → (∀ i ∈ A, dual i ∈ A) →
      (∀ y ∈ A, ∀ z ∈ A, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ A) →
      (∑ i ∈ A, d i ^ 2) *
          ∑ w ∈ B.filter (fun w => ∀ i ∈ A, CatLib.TensorCategory.Centralize (X w) (X i)), d w ^ 2 =
        ∑ w ∈ B, ∑ i ∈ A, d i * d w * (d w * endScalar k (Pivotal.encircle (X i) (Y i) (X w))) := by
    intro A B hA hAdual hAdec
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hr : ∑ i ∈ A, d i * d w * (d w * endScalar k (Pivotal.encircle (X i) (Y i) (X w))) =
        d w ^ 2 * ∑ i ∈ A, d i * endScalar k (Pivotal.encircle (X i) (Y i) (X w)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hr, h.sum_mul_coeff_encircle one e1 dual hdual A hA hAdual hAdec w]
    split_ifs <;> ring
  rw [aux K L hone hKdual hKdec, aux L K hone' hLdual hLdec, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [h.mul_coeff_encircle_comm w i]
  ring

omit [BraidedCategory C] in
/-- In characteristic zero the sum of the squares of the dimensions over a nonempty set of
members of a normalised frame is not zero. -/
theorem sum_sq_ne_zero [CharZero k] [Fintype I] (hD : ∀ V : C, Nonempty (Decomp X V))
    (K : Finset I) (hK : K.Nonempty) : ∑ i ∈ K, d i ^ 2 ≠ 0 := by
  have : Nonempty K := hK.to_subtype
  rw [← Finset.sum_coe_sort K fun i => d i ^ 2]
  classical
  exact sum_ne_zero_of_nonneg_roots _ (fun i => pow_ne_zero 2 (h.ne_zero i))
    fun i => h.exists_monic_aeval_sq hD i

end SquaredNorm.IsNormalizedFrame
