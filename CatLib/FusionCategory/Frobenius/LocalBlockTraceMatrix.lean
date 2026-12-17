/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:40:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockTraceWeight
import all CatLib.FusionCategory.Dimension.BlockGram

/-! # Signed multiplicity matrices between blocks with a common right endpoint -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter PivotalPair
attribute [local instance 2000] RightRigidCategory.rightDual

variable [Simple U] [Simple V] {W : A} (w : Retract W (𝟙_ A))
  (l : (𝟙_ A ⟶ 𝟙_ A) →ₗ[ℂ] ℂ) (p : 𝟭 A ≅ doubleDual A)
  (good : ∀ i : SimpleClass A, measuredTrace ℂ l _ (p.hom.app i.rep) ≠ 0 ∧
    MeasuredBalanced ℂ l (p.app i.rep))

omit [Simple U] in
private theorem signed_vanish {t : SimpleClass A} {T : PivotalPair A} (ht : ¬ block u w t.rep)
    (h : block u w T.obj) : signedMultiplicity ℂ (simplePair p t) T = 0 := by
  have zero (f : t.rep ⟶ T.obj) : f = 0 := by
    by_contra ne
    let := mono_of_nonzero_from_simple ne
    exact ht ((block u w).prop_of_mono f h)
  let : Subsingleton ((simplePair p t).obj ⟶ T.obj) :=
    ⟨fun f g => (zero f).trans (zero g).symm⟩
  simp [signedMultiplicity, Module.finrank_zero_of_subsingleton]

variable [Fintype (SimpleClass A)]

private theorem restrict_signed (T : PivotalPair A) (h : block u w T.obj) :
    ∑ t : Labels u w, (signedMultiplicity ℂ (simplePair p t.val) T : ℂ) * degree u p t.val =
      ∑ t : SimpleClass A, (signedMultiplicity ℂ (simplePair p t) T : ℂ) * degree u p t := by
  let f (t : SimpleClass A) := (signedMultiplicity ℂ (simplePair p t) T : ℂ) * degree u p t
  have hz : ∑ t : {i : SimpleClass A // ¬ block u w i.rep}, f t.val = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [f, signed_vanish u w p t.property h]
  change _ = ∑ t : SimpleClass A, f t
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => block u w i.rep) f, hz, add_zero]

include good in
theorem signed_forward {i : SimpleClass A} (hi : block u v i.rep) (j : Labels v w) :
    ∑ t : Labels u w, (signedMultiplicity ℂ (simplePair p t.val)
      (simplePair p i ⊗ simplePair p j.val) : ℂ) * degree u p t.val =
      degree u p i * degree v p j.val := by
  let : Simple (simplePair p i).obj := inferInstanceAs (Simple i.rep)
  rw [restrict_signed u w p _ (tensor_mem_block u w hi.1 j.property.2)]
  exact signed_character ℂ l p good (simplePair p i) (good i).2 u v
    (rightUnitAction_of_column ℂ v hi.2) j.val

include good in
theorem signed_reverse {i : SimpleClass A} (hi : block u v i.rep) (t : Labels u w) :
    ∑ j : Labels v w, (signedMultiplicity ℂ (simplePair p t.val)
      (simplePair p i ⊗ simplePair p j.val) : ℂ) * degree v p j.val =
      reverseDegree v p i * degree u p t.val := by
  let : Simple (simplePair p i).obj := inferInstanceAs (Simple i.rep)
  let : Simple (dual (simplePair p i)).obj := simple_rightDual ℂ i.rep
  let T := dual (simplePair p i) ⊗ simplePair p t.val
  have h : block v w T.obj := tensor_mem_block v w (dual_row v hi.2) t.property.2
  have e := (restrict_signed v w p T h).trans (signed_character ℂ l p good
    (dual (simplePair p i)) (MeasuredBalanced.dual ℂ l (good i).2) v u
    (rightUnitAction_dual_of_row ℂ u hi.1) t.val)
  simp only [T, signed_reciprocity ℂ l p good i t.val] at e
  exact e

/-- Contracting the same scalar matrix on either side compares the
two quadratic sums. No positivity or choice of square root is needed. -/
private theorem contraction {I J : Type*} [Fintype I] [Fintype J] (m : I → J → ℂ)
    (d : I → ℂ) (e : J → ℂ) (a b : ℂ)
    (f : ∀ i, ∑ j, m i j * e j = a * d i)
    (g : ∀ j, ∑ i, m i j * d i = b * e j) :
    a * ∑ i, d i ^ 2 = b * ∑ j, e j ^ 2 := by
  calc
    _ = ∑ i, ∑ j, m i j * e j * d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, f, mul_assoc, sq]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_right_comm (m _ j) (e j)]
      rw [← Finset.sum_mul, g, mul_assoc, sq]

include good in
theorem compare_squares {i : SimpleClass A} (hi : block u v i.rep) :
    degree u p i * ∑ j : Labels v w, degree v p j.val ^ 2 =
      reverseDegree v p i * ∑ t : Labels u w, degree u p t.val ^ 2 :=
  contraction (I := Labels v w) (J := Labels u w) (fun j t => (signedMultiplicity ℂ (simplePair p t.val)
    (simplePair p i ⊗ simplePair p j.val) : ℂ))
    (fun j => degree v p j.val) (fun t => degree u p t.val)
    (degree u p i) (reverseDegree v p i)
    (signed_forward u v w l p good hi) (signed_reverse u v w l p good hi)

end CatLib.Frobenius.LocalBlock
