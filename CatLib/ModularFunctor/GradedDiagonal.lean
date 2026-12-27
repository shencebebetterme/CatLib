/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:16:19 +08:00
-/
module

public import CatLib.ModularFunctor.GradedBlowup
public import CatLib.ModularFunctor.PointedRefinement

/-! # Diagonal stabilizations and graded surgery

Independent colours on a diagonal matrix give products of fixed-degree
Gauss sums. For a diagonal matrix with entries of absolute value one
there is a unique characteristic degree. On this degree the signature
correction cancels the full product of Gauss factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k C G ι : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] [CommGroup G]
    (r : RibbonStructure C) (hm : r.IsModular k) (γ : FusionGrading k C G)
    {c : G} {a : ι → ℤ} (ha : ∀ i, IsUnit (a i))

include ha in
theorem characteristic_diagonal_iff [Fintype ι] [DecidableEq ι] (y : ι → G) :
    IsCharacteristic (diagonal a) c y ↔ y = fun _ => c := by
  rw [IsCharacteristic, funext_iff]
  apply forall_congr'
  intro i
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [diagonal_apply_ne _ hj.symm, zpow_zero])
    (by simp), diagonal_apply_eq]
  rcases Int.isUnit_iff.mp (ha i) with h|h <;> simp [h]

include ha in
theorem diagonal_signature [Fintype ι] [DecidableEq ι] :
    ((diagonal a).map (Int.cast : ℤ → ℝ)).signature = ∑ i, a i := by
  have term (i : ι) : a i =
      (if 0 < (a i : ℝ) then (1 : ℤ) else 0) - if (a i : ℝ) < 0 then 1 else 0 := by
    rcases Int.isUnit_iff.mp (ha i) with h|h <;> norm_num [h]
  rw [signature, diagonal_map Int.cast_zero, posInertia_diagonal, negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  conv_rhs => rw [Fintype.sum_congr _ _ term]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

omit [CharZero k] in
theorem pointedSector_diagonal [Fintype ι] [LinearOrder ι]
    (hd : ∀ i, ribbonSimpleDimensionOver k r i = 1) (a : ι → ℤ) (y : ι → G) :
    pointedSector r γ (diagonal a) y = ∏ i, gaussSector r γ (y i) (a i) := by
  unfold pointedSector sector gaussSector
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  have row (i : ι) : rowWeight (twistScalar k r) (r.sMatrix k) (diagonal a) x i =
      twistScalar k r (x i) ^ a i := by
    rw [rowWeight, diagonal_apply_eq, Finset.prod_eq_one, mul_one]
    intro j hj
    rw [diagonal_apply_ne _ (Finset.mem_filter.mp hj).2.ne, zpow_zero]
  by_cases h : γ.degree ∘ x = y
  · subst y
    simp only [colourWeight, row, hd, one_pow, one_mul, Function.comp_apply, ite_true]
  · have he : ∃ i, γ.degree (x i) ≠ y i := not_forall.mp (mt funext h)
    obtain ⟨i,hi⟩ := he
    simp only [h, ite_false]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]

variable [Finite G] (hc : c * c = 1)
    (ht : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) =
      (χ c : k) • 𝟙 _)
    (D : kˣ) (hD : (D : k) ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)

include hm ha hc ht hD

/-- Any finite collection of split blow-ups, in the characteristic degree. -/
theorem graded_blowups (s : Finset ι) (n : ℕ) (σ : ℤ) (v : k) :
    let b := surgeryAnomaly k r hm D
    surgeryScalar D b (n+s.card) (σ - ∑ i ∈ s, a i) (v * ∏ i ∈ s, gaussSector r γ c (a i)) =
      surgeryScalar D b n σ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Finset.prod_insert hi,
      ← Nat.add_assoc, add_comm (a i), ← sub_sub, mul_comm (gaussSector r γ c (a i)), ← mul_assoc]
    have h := graded_blowup r hm γ hc ht D hD (n+s.card) (σ - ∑ j ∈ s, a j)
      (v * ∏ j ∈ s, gaussSector r γ c (a j))
    rcases Int.isUnit_iff.mp (ha i) with h'|h' <;> rw [h']
    · exact h.1.trans ih
    · rw [sub_neg_eq_add]
      exact h.2.trans ih

end CatLib.ModularFunctor.GradedSurgery
