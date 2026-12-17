/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:52:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockDimension
import all CatLib.FusionCategory.Frobenius.LocalBlockTraceMatrix
import all CatLib.FusionCategory.Frobenius.LocalBlockDimension
import all CatLib.FusionCategory.Dimension.BlockGram

/-! # Comparing restricted categorical dimensions by a signed multiplicity matrix -/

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

variable [Simple U] [Simple V]
  (l : (𝟙_ A ⟶ 𝟙_ A) →ₗ[ℂ] ℂ) (p : 𝟭 A ≅ doubleDual A)
  (good : ∀ i : SimpleClass A, measuredTrace ℂ l _ (p.hom.app i.rep) ≠ 0 ∧
    MeasuredBalanced ℂ l (p.app i.rep))

/-- The squared-norm sum over simple objects selected by E.
For dimension comparisons E will be supported in the designated block. -/
def restrictedDimension (E : ObjectProperty A) : ℂ := by
  let := SimpleClass.fintype ℂ A
  exact ∑ i : SimpleClass A, if E i.rep then blockNorm ℂ u v i else 0

abbrev RestrictedLabels (E : ObjectProperty A) := {i : SimpleClass A // E i.rep}

variable (E F : ObjectProperty A) [E.IsStableUnderRetracts] [F.IsStableUnderRetracts]

private theorem signed_zero {t : SimpleClass A} {T : PivotalPair A} (ht : ¬ E t.rep)
    (h : E T.obj) : signedMultiplicity ℂ (simplePair p t) T = 0 := by
  have zero (f : t.rep ⟶ T.obj) : f = 0 := by
    by_contra ne
    let := mono_of_nonzero_from_simple ne
    let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) t.rep
    let := injective_of_projective t.rep
    exact ht (E.prop_of_retract
      (⟨f,Injective.factorThru (𝟙 _) f,Injective.comp_factorThru ..⟩ : Retract t.rep T.obj) h)
  let : Subsingleton ((simplePair p t).obj ⟶ T.obj) :=
    ⟨fun f g => (zero f).trans (zero g).symm⟩
  simp [signedMultiplicity, Module.finrank_zero_of_subsingleton]

section
variable [Fintype (SimpleClass A)]

private theorem signed_restrict (T : PivotalPair A) (h : E T.obj) :
    ∑ t : RestrictedLabels E, (signedMultiplicity ℂ (simplePair p t.val) T : ℂ) * degree u p t.val =
      ∑ t : SimpleClass A, (signedMultiplicity ℂ (simplePair p t) T : ℂ) * degree u p t := by
  let f (t : SimpleClass A) := (signedMultiplicity ℂ (simplePair p t) T : ℂ) * degree u p t
  have hz : ∑ t : {i : SimpleClass A // ¬ E i.rep}, f t.val = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [f, signed_zero p E t.property h]
  change _ = ∑ t : SimpleClass A, f t
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => E i.rep) f, hz, add_zero]

include good in
private theorem compare_restricted_squares {i : SimpleClass A} (hi : block u v i.rep)
    (f : ∀ X, F X → E (i.rep ⊗ X)) (g : ∀ X, E X → F ((i.repᘁ : A) ⊗ X)) :
    degree u p i * ∑ j : RestrictedLabels F, degree v p j.val ^ 2 =
      reverseDegree v p i * ∑ t : RestrictedLabels E, degree u p t.val ^ 2 := by
  let : Simple (simplePair p i).obj := inferInstanceAs (Simple i.rep)
  let : Simple (dual (simplePair p i)).obj := simple_rightDual ℂ i.rep
  refine contraction (I := RestrictedLabels F) (J := RestrictedLabels E)
    (fun j t => (signedMultiplicity ℂ (simplePair p t.val)
      (simplePair p i ⊗ simplePair p j.val) : ℂ))
    (fun j => degree v p j.val) (fun t => degree u p t.val)
    (degree u p i) (reverseDegree v p i) ?_ ?_
  · intro j
    exact (signed_restrict u p E (simplePair p i ⊗ simplePair p j.val) (f _ j.property)).trans
      (signed_character ℂ l p good (simplePair p i) (good i).2 u v
        (rightUnitAction_of_column ℂ v hi.2) j.val)
  · intro t
    let T := dual (simplePair p i) ⊗ simplePair p t.val
    have e := (signed_restrict v p F T (g _ t.property)).trans (signed_character ℂ l p good
      (dual (simplePair p i)) (MeasuredBalanced.dual ℂ l (good i).2) v u
      (rightUnitAction_dual_of_row ℂ u hi.1) t.val)
    simp only [T, signed_reciprocity ℂ l p good i t.val] at e
    exact e
end

omit [E.IsStableUnderRetracts] in
include good in
private theorem weighted_restricted (he : E ≤ block u v) :
    letI := SimpleClass.fintype ℂ A
    weight v l * restrictedDimension u v E =
      weight u l * ∑ t : RestrictedLabels E, degree u p t.val ^ 2 := by
  let := SimpleClass.fintype ℂ A
  unfold restrictedDimension
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ i : SimpleClass A,
      i ∈ Finset.univ.filter (fun i => E i.rep) ↔ E i.rep), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [norm_eq_mul u v p, mul_left_comm, ← degree_balance u v l p good (he _ t.property)]
  ring

variable {W : A} [Simple W] (w : Retract W (𝟙_ A))

/-- Equation (9.4) of Burciu–Palcoux–Shen. Neither support nor either
ambient block in the chosen column has to be inhabited. -/
theorem restricted_transport_of_column (J : A) [Simple J] (hj : block u v J)
    (he : E ≤ block u w) (hf : F ≤ block v w)
    (f : ∀ X, F X → E (J ⊗ X)) (g : ∀ X, E X → F ((Jᘁ : A) ⊗ X)) :
    restrictedDimension u w E = restrictedDimension v w F := by
  let := SimpleClass.fintype ℂ A
  obtain ⟨l,p,good⟩ := exists_balanced_functional (C := A) ℂ
  let i := SimpleClass.of J
  let e : i.rep ≅ J := SimpleClass.repOfIso J
  have hi := block_of_retract u v (Retract.ofIso e) hj
  have hn : degree u p i ≠ 0 := left_ne_zero_of_mul
    ((norm_eq_mul u v p i) ▸ blockNorm_ne_zero ℂ u v hi :
      degree u p i * reverseDegree v p i ≠ 0)
  -- The diagonal unit in this column already detects its weight.
  have hu : block w w W := ⟨unit_row ℂ w,(columnUnit ℂ w).property⟩
  have ht : block w w (SimpleClass.of W).rep :=
    block_of_retract w w (Retract.ofIso (SimpleClass.repOfIso W)) hu
  exact contract_weight hn (weight_ne_zero w w l p good ht)
    (degree_balance u v l p good hi)
    (compare_restricted_squares u v l p good E F hi
      (fun X h => E.prop_of_retract (Retract.ofIso (whiskerRightIso e X)) (f X h))
      (fun X h => F.prop_of_retract
        (Retract.ofIso (whiskerRightIso (dualIso e).symm X)) (g X h)))
    (weighted_restricted u w l p good E he) (weighted_restricted v w l p good F hf)

/-- Specialization to a column with a chosen nonempty block. -/
theorem restricted_transport (J : A) [Simple J] (hj : block u v J)
    (he : E ≤ block u w) (hf : F ≤ block v w)
    (f : ∀ X, F X → E (J ⊗ X)) (g : ∀ X, E X → F ((Jᘁ : A) ⊗ X))
    (_hw : ∃ t : SimpleClass A, block u w t.rep) :
    restrictedDimension u w E = restrictedDimension v w F :=
  restricted_transport_of_column u v E F w J hj he hf f g

end CatLib.Frobenius.LocalBlock
