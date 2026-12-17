/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:16:35 +08:00
-/
module

public import CatLib.Modular.WZW.PivotTrace
public import CatLib.Modular.WZW.Reduction

/-! # Evaluating the character of a graded quantum-group module

The cleared Weyl formula below is an equality of formal weight sums.
Evaluation gives the WZW character at every shifted alcove point. At
the vacuum this computes the pivotal dimension of the actual module
using the specialized Hopf pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier QuantumGroup.Lusztig Weight
open scoped Classical
variable (t : DynkinType) (k : ℕ)

/-- The formal product `e^x ∑ w, det(w) e^(w y)` on the weight lattice. -/
def translatedSum (x y : t.levelForm.lattice) : t.levelForm.lattice →₀ ℂ :=
  ∑ w : t.WeylGroup, Finsupp.single
    (x + (⟨w.val y, t.levelForm.stable w y⟩ : t.levelForm.lattice)) (sign (t.rootPairing ℝ) w)

/-- The value of the monomial of weight `x` at the shifted label `b`. -/
def phase (b : Weight t k) (x : t.levelForm.lattice) : ℂ :=
  weightExponential t.levelForm.form (t.shiftedLevel k) b.shifted (Multiplicative.ofAdd x)

theorem phase_add (b : Weight t k) (x y : t.levelForm.lattice) :
    t.phase k b (x+y) = t.phase k b x * t.phase k b y :=
  map_mul (weightExponential t.levelForm.form (t.shiftedLevel k) b.shifted)
    (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

@[simp] theorem phase_zero (b : Weight t k) : t.phase k b 0 = 1 :=
  map_one (weightExponential t.levelForm.form (t.shiftedLevel k) b.shifted)

/-- Evaluation of the translated sum factors into its shift and the
normalized S entry. -/
theorem eval_translatedSum (x : t.levelForm.lattice) (a b : Weight t k) :
    weylScale (t.LevelGroup k) t.positiveCount *
      evalWeight t.levelForm.form (t.shiftedLevel k) b.shifted (t.translatedSum x a.shifted) =
      t.phase k b x * t.normalizedS k a b := by
  rw [normalizedS_apply, translatedSum, map_sum, mul_left_comm (t.phase k b x)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [evalWeight, Finsupp.linearCombination_single, smul_eq_mul]
  change _ * t.phase k b (x + ⟨_, t.levelForm.stable w a.shifted⟩) = _
  rw [phase_add, mul_left_comm, t.levelForm.symmetric.eq (w.val a.shifted)]
  rfl

variable {X : t.Representations k} {I : Type*} [Fintype I]
  (p : WeightBasis (t.quantumDatum k) X I)

/-- The Weyl character formula with the denominator cleared, in the
coefficient model of the group algebra. Each basis vector contributes
one copy of its integral weight. -/
def HasWeylCharacter (a : Weight t k) : Prop :=
  (∑ i, t.translatedSum (t.dynkinCoordinates.symm (p.degree i)) (vacuum t k).shifted) =
    t.translatedSum 0 a.shifted

/-- The formal character formula implies the normalized character on
the entire regular spectrum. -/
theorem character_of_weights (a : Weight t k) (ha : t.HasWeylCharacter k p a) (b : Weight t k) :
    ∑ i, t.phase k b (t.dynkinCoordinates.symm (p.degree i)) = t.character k a.val b := by
  rw [character_alcove, eq_div_iff (t.normalizedS_vacuum_ne_zero k b), Finset.sum_mul]
  simp_rw [← t.eval_translatedSum k _ (vacuum t k) b]
  rw [← Finset.mul_sum, ← map_sum, show _ = _ from ha, eval_translatedSum, phase_zero, one_mul]

/-- The pivotal dimension of a module with the Weyl character is the
positive sine product for its highest label. -/
theorem pivotalDim_eq_qdim (a : Weight t k) (ha : t.HasWeylCharacter k p a) :
    ((t.pivotal k).dim X).asHom.hom.hom (1 : ℂ) = (a.qdim : ℂ) := by
  rw [pivotalDim_weightBasis t k p, ← character_qdim t k a, ← character_of_weights t k p a ha]
  rw [show (fun i => t.phase k (vacuum t k) (t.dynkinCoordinates.symm (p.degree i))) =
      (fun i => t.pivotPhase k (p.degree i)) from by
    funext i
    unfold phase
    rw [shifted_vacuum]
    rfl]

end CatLib.WZW.DynkinType
