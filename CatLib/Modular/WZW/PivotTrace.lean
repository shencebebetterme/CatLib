/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:14:43 +08:00
-/
module

public import CatLib.Modular.WZW.Pivot
public import CatLib.Modular.WZW.Representations
public import CatLib.Modular.WZW.Gaussian
public import CatLib.Modular.WZW.Pairing
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Pivotal trace as a specialization of the integral weight character

The action of `K_{2ρ}` in weight `a` has eigenvalue
`exp(2πi (ρ,a)/(k+h∨))`, with the same normalization as the Kac–Peterson
matrix. Evaluating the pivotal trace on `1 : ℂ` therefore gives a weighted
sum of the diagonal entries in any homogeneous basis. For the identity
this evaluates the weight character at the Weyl vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)

/-- The integral exponent of a torus word on a weight vector. -/
def wordExponent (w : List (Fin t.rank)) (a : Fin t.rank → ℤ) : ℤ :=
  (w.map fun i => (t.d i : ℤ) * a i).sum

private theorem wordExponent_real (w : List (Fin t.rank)) (a : Fin t.rank → ℤ) :
    (t.wordExponent w a : ℝ) = t.lacing *
      (t.rootPairing ℝ).toLinearMap (t.rootWord w) (t.dynkinCoordinates.symm a) := by
  induction w with
  | nil => simp [wordExponent, rootWord]
  | cons i w ih =>
    have e := t.dynkinCoordinates_apply (t.dynkinCoordinates.symm a) i
    rw [Equiv.apply_symm_apply, t.levelForm.symmetric.eq, t.levelForm_simple] at e
    change (((t.d i : ℤ) * a i + t.wordExponent w a : ℤ) : ℝ) =
      (t.lacing : ℝ) * (t.rootPairing ℝ).toLinearMap
        ((t.rootPairing ℝ).root (t.simpleIndex ℝ i) + t.rootWord w) (t.dynkinCoordinates.symm a)
    rw [Int.cast_add, ih, map_add, LinearMap.add_apply, mul_add, Int.cast_mul, Int.cast_natCast,
      e, ← mul_assoc, ← Nat.cast_mul, Nat.mul_comm, Nat.div_mul_cancel (t.d_dvd_lacing i)]

/-- The symmetrizer supplies the exact lacing factor in the exponent. -/
theorem pivotExponent_eq (a : Fin t.rank → ℤ) :
    (t.wordExponent t.pivotWord a : ℝ) = t.lacing *
      (2 * t.levelForm.form t.weylVector (t.dynkinCoordinates.symm a)) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have e := t.shifted_vacuum_form 0 (t.dynkinCoordinates.symm a)
  rw [Weight.shifted_vacuum] at e
  rw [t.wordExponent_real, pivotWord, t.exists_twice_weyl_word.choose_spec,
    map_smul, LinearMap.smul_apply, smul_eq_mul, e]

variable (k : ℕ)

/-- The value of the weight character at the WZW pivot. -/
def pivotPhase (a : Fin t.rank → ℤ) : ℂ :=
  Complex.exp ((t.levelForm.form t.weylVector (t.dynkinCoordinates.symm a) /
    t.shiftedLevel k : ℝ) * (2 * (Real.pi : ℂ) * Complex.I))

theorem weight_pivotWord (a : Fin t.rank → ℤ) :
    weight (t.q k) (t.wordExponent t.pivotWord a) = t.pivotPhase k a := by
  have e : (t.wordExponent t.pivotWord a : ℂ) = (t.lacing : ℂ) *
      (2 * (t.levelForm.form t.weylVector (t.dynkinCoordinates.symm a) : ℂ)) := by
    simpa using congrArg Complex.ofReal (t.pivotExponent_eq a)
  have h : (t.lacing : ℂ) ≠ 0 := by exact_mod_cast t.lacing_pos.ne'
  rw [weight_eq, q, Units.val_mk0, ← Complex.exp_int_mul, e, pivotPhase, shiftedLevel]
  congr 1
  push_cast
  field_simp

@[simp] theorem pivotPhase_zero : t.pivotPhase k 0 = 1 := by
  rw [← t.weight_pivotWord, wordExponent]
  have e (w : List (Fin t.rank)) :
      (w.map fun i => (t.d i : ℤ) * (0 : Fin t.rank → ℤ) i).sum = 0 := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.map_cons, List.sum_cons, ih, Pi.zero_apply, mul_zero, zero_add]
  rw [e, weight_zero]

variable {X : t.Representations k}

theorem word_action {a : Fin t.rank → ℤ} {x : X.V}
    (h : HasWeight (t.quantumDatum k) X a x) (w : List (Fin t.rank)) :
    X.ρ (specializedWord (t.quantumDatum k) w).val x =
      weight (t.q k) (t.wordExponent w a) • x := by
  let D := t.quantumDatum k
  induction w with
  | nil =>
    change X.ρ (specialize D 1) x = weight (t.q k) 0 • x
    rw [map_one, map_one, Module.End.one_apply, weight_zero, one_smul]
  | cons i w ih =>
    have he : weight (D.param i) (a i) = weight (t.q k) (t.d i * a i) :=
      (map_local_weight _ _ (eval_weight (t.q k)) (t.d i) (a i)).symm.trans (eval_weight _ _)
    change X.ρ (specialize D (Lusztig.torus D i * (integralWord D w).val)) x =
      weight (t.q k) (t.d i * a i + t.wordExponent w a) • x
    rw [map_mul, map_mul, Module.End.mul_apply]
    change X.ρ (specialize (t.quantumDatum k) (Lusztig.torus (t.quantumDatum k) i))
      (X.ρ (specializedWord (t.quantumDatum k) w).val x) = _
    rw [ih, map_smul, h i, he, smul_smul, weight_add, mul_comm]

/-- Evaluation of the actual pivotal element on an integral weight vector. -/
theorem pivot_action {a : Fin t.rank → ℤ} {x : X.V}
    (h : HasWeight (t.quantumDatum k) X a x) :
    X.ρ (t.pivot k).val x = t.pivotPhase k a • x := by
  rw [pivot, t.word_action k h, t.weight_pivotWord]

/-- The left categorical trace is the ordinary trace of the pivot times the endomorphism. -/
theorem pivotalTrace (f : X ⟶ X) :
    ((t.pivotal k).leftTrace f).hom.hom (1 : ℂ) =
      LinearMap.trace ℂ X.V (X.ρ (t.pivot k).val ∘ₗ f.hom.hom) := by
  rw [PivotalStructure.leftTrace, pivotalEndTrace, FiniteModuleRep.trace_bidualMap]
  apply congrArg (LinearMap.trace ℂ X.V)
  ext x
  exact (Module.evalEquiv ℂ X.V).symm_apply_apply (X.ρ (t.pivot k).val (f.hom.hom x))

variable {I : Type*} [Fintype I] (p : WeightBasis (t.quantumDatum k) X I)

/-- In a homogeneous basis, each diagonal coefficient is weighted by its pivotal phase. -/
theorem pivotalTrace_weightBasis (f : X ⟶ X) :
    ((t.pivotal k).leftTrace f).hom.hom (1 : ℂ) =
      ∑ i, t.pivotPhase k (p.degree i) * p.basis.repr (f.hom.hom (p.basis i)) i := by
  classical
  rw [t.pivotalTrace, LinearMap.trace_eq_matrix_trace ℂ p.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, ← f.comm,
    t.pivot_action k (p.toral i), map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- In particular the pivotal dimension evaluates the weight character. -/
theorem pivotalDim_weightBasis :
    ((t.pivotal k).dim X).asHom.hom.hom (1 : ℂ) =
      ∑ i, t.pivotPhase k (p.degree i) := by
  classical
  rw [← PivotalStructure.leftTrace_id, t.pivotalTrace_weightBasis k p]
  refine Finset.sum_congr rfl fun i _ => ?_
  change t.pivotPhase k (p.degree i) * p.basis.repr (p.basis i) i = _
  simp

end CatLib.WZW.DynkinType
