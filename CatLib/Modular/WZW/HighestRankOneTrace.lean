/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:05:49 +08:00
-/
module

public import CatLib.Modular.WZW.HighestRankOne
public import CatLib.Modular.WZW.SimpleHighest
public import CatLib.Modular.WZW.QuantumDimensions
public import CatLib.TensorCategory.Pivotal.DualTrace

/-! # Type A₁ simple modules and their pivotal dimensions

The isomorphism with the chosen graded simple sends its distinguished
highest vector to the class of one. On the divided lowering basis the
pivotal trace is a geometric sum. Its value is the one-root Weyl product.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ} (a : Weight A₁ k)

/-- The chosen simple identified with the explicit graded cyclic quotient. -/
def simpleIso_A1 : a.simpleModule a.realizable_A ≅ a.highestModule_A1 :=
  a.simpleIso a.realizable_A a.highestModule_A1_highest

theorem simpleIso_A1_vector :
    a.simpleIso_A1.hom.val.hom.hom (a.simpleVector a.realizable_A) = a.highestVector :=
  a.simpleIso_vector a.realizable_A a.highestModule_A1_highest

/-- The canonical projection has trivial kernel in rank one. -/
instance isIso_simpleProjection_A1 : IsIso (a.simpleProjection a.realizable_A) := by
  let e : a.highestQuotient ≅ (a.simpleModule a.realizable_A).obj.asModuleRep :=
    (FiniteModuleRep.toAll _ _).mapIso ((WeightModule.forget _).mapIso a.simpleIso_A1.symm)
  suffices a.simpleProjection a.realizable_A = e.hom by rw [this]; infer_instance
  apply Lusztig.highest_hom_ext ((A₁).quantumDatum k) a.val
  have he : a.simpleIso_A1.inv.val.hom.hom (a.simpleIso_A1.hom.val.hom.hom
      (a.simpleVector a.realizable_A)) = a.simpleVector a.realizable_A :=
    congrArg (fun f : a.simpleModule a.realizable_A ⟶ a.simpleModule a.realizable_A =>
      f.val.hom.hom (a.simpleVector a.realizable_A)) a.simpleIso_A1.hom_inv_id
  rw [a.simpleIso_A1_vector] at he
  exact (Lusztig.highestLift_vector _ _
    (a.simpleVector_highest a.realizable_A).toBoundedHighest).trans he.symm

theorem finrank_simpleModule_A1 :
    Module.finrank ℂ (a.simpleModule a.realizable_A).obj.V = a.val 0 + 1 := by
  let e := (ModuleRep.forget _ _).mapIso (asIso (a.simpleProjection a.realizable_A))
  exact e.toLinearEquiv.finrank_eq.symm.trans a.finrank_highestQuotient_A1

private theorem pivotWord_length_A1 (k : ℕ) : (A₁).pivotWord.length = 1 := by
  have h (w : List (Fin 1)) : wordPairing ((A₁).quantumDatum k) w 0 = (w.length : ℤ) * 2 := by
    induction w with
    | nil => simp [wordPairing]
    | cons i w ih =>
      rw [Subsingleton.elim i 0]
      change (((A₁).d 0 : ℤ) * ((A₁).quantumDatum k).A 0 0 +
          wordPairing ((A₁).quantumDatum k) w 0) = _
      rw [ih, CartanDatum.diag, List.length_cons, Nat.cast_add, Nat.cast_one]
      norm_num [DynkinType.d]
      ring
  have e := (A₁).pivotWord_pairing k 0
  rw [h] at e
  norm_num [DynkinType.d] at e
  omega

theorem pivotPhase_A1 (k : ℕ) (μ : Fin 1 → ℤ) :
    (A₁).pivotPhase k μ = weight ((A₁).q k) (μ 0) := by
  rw [← DynkinType.weight_pivotWord]
  have h (w : List (Fin 1)) : (A₁).wordExponent w μ = (w.length : ℤ) * μ 0 := by
    induction w with
    | nil => simp [DynkinType.wordExponent]
    | cons i w ih =>
      rw [Subsingleton.elim i 0]
      change (((A₁).d 0 : ℤ) * μ 0 + (A₁).wordExponent w μ) = _
      rw [ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      norm_num [DynkinType.d]
      ring
  rw [h, pivotWord_length_A1 k, Nat.cast_one, one_mul]

theorem sum_weight {K ι : Type*} [Field K] (D : Datum K ι) (i : ι) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), weight (D.param i) (n - (j : ℤ) * 2) =
      quantumInteger K (D.param i) ((n : ℤ) + 1) := by
  induction n with
  | zero => simp [quantumInteger_one]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.cast_succ, quantumInteger_add _ ((n : ℤ)+1),
      quantumInteger_one, mul_one, ← ih, Finset.mul_sum, Nat.cast_zero, zero_mul, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← weight_add]
    congr 1
    omega

private theorem rootExponent_A1 :
    a.rootExponent ((A₁).simplePositive 0) = (a.val 0 : ℤ) + 1 := by
  have h := a.cast_rootExponent ((A₁).simplePositive 0)
  rw [a.rootValue_simple] at h
  norm_num [DynkinType.lacing, DynkinType.d] at h
  exact_mod_cast h

/-- At this level the one-root Weyl product is the quantum integer `[m+1]`. -/
theorem qdim_eq_quantumInteger_A1 :
    (a.qdim : ℂ) = quantumInteger ℂ ((A₁).q k) ((a.val 0 : ℤ)+1) := by
  let : Unique (A₁).PositiveRoot := (A₁).positiveRootUnique rfl
  let : Fintype (A₁).PositiveRoot := (A₁).positiveRootFintype
  have e : (default : (A₁).PositiveRoot) = (A₁).simplePositive 0 := Subsingleton.elim _ _
  rw [← a.quantumProduct_eq_qdim, Fintype.prod_unique, Fintype.prod_unique, e,
    quantumFactor, quantumFactor, a.rootExponent_A1, rootExponent_A1, quantumInteger]
  simp [vacuum, zpow_neg]

/-- The pivotal dimension of the actual graded quotient equals the WZW dimension. -/
theorem highestModule_A1_pivotalDim :
    (((A₁).weightPivotal k).dim a.highestModule_A1).asHom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) := by
  let : Fintype a.highestModule_A1.Index := inferInstanceAs (Fintype (Fin (a.val 0+1)))
  rw [DynkinType.weightPivotalDim, qdim_eq_quantumInteger_A1]
  change ∑ j : Fin (a.val 0+1), (A₁).pivotPhase k (a.highestModule_A1.p.degree j) = _
  simp_rw [pivotPhase_A1, a.highestModule_A1_degree]
  have h := sum_weight ((A₁).quantumDatum k) 0 (a.val 0)
  rw [show ((A₁).quantumDatum k).param 0 = (A₁).q k by
    simp [Datum.param, DynkinType.quantumDatum, DynkinType.d], ← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- The same dimension formula for the chosen graded simple representative. -/
theorem simpleModule_A1_pivotalDim :
    (((A₁).weightPivotal k).dim (a.simpleModule a.realizable_A)).asHom.val.hom.hom (1 : ℂ) =
      (a.qdim : ℂ) := by
  rw [FusionCenter.pivotalDimension_iso _ a.simpleIso_A1]
  exact a.highestModule_A1_pivotalDim

end CatLib.WZW.Weight
