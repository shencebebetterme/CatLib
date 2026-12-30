/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:39:41 +08:00
-/
module

public import CatLib.FusionCategory.Center.NumberedInductionGram
public import CatLib.LinearAlgebra.PrescribedGramRows
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionRing.Table.CodegreeMatrix

/-! # Integral Gram obstructions from central induction

A central simple determines a row of nonnegative restriction multiplicities.
Deleting the tensor-unit row still leaves an integral Gram decomposition.
The table formula uses both left and right multiplication and specializes
to the usual Casimir matrix for a commutative table.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Matrix
open scoped Classical
namespace CatLib.FusionTable

/-- Inner products of left and right multiplication on the basis of a fusion table. -/
def restrictionGram {n : ℕ} (t : FusionTable n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => ∑ l, ∑ k, t i l k * t l j k

/-- For a commutative table the mixed Gram entries are the entries of the integral Casimir. -/
theorem restrictionGram_map_eq_codegreeMatrix {n : ℕ} (t : FusionTable n)
    (comm : ∀ i j k, t i j k = t j i k) :
    t.restrictionGram.map (Nat.castRingHom ℤ) = t.codegreeMatrix := by
  ext i j
  simp only [restrictionGram,codegreeMatrix,Matrix.map_apply,Matrix.of_apply,Matrix.sum_apply,
    Matrix.mul_apply,Matrix.transpose_apply,map_sum,map_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [comm i l k]; rfl

section Category
open FusionCenter
attribute [local instance] centerRigid
variable (K : Type*) [Field K] [IsAlgClosed K] {C : Type*} [Category* C] [Abelian C] [Linear K C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory K C]
    [Fintype (SimpleClass C)] [IsFusionCategory K (Center C)] [Fintype (SimpleClass (Center C))]
    {n : ℕ} (e : Fin n ≃ SimpleClass C)

/-- With central simples indexing rows, restriction realizes the mixed Gram matrix integrally. -/
theorem restrictionGram_eq_transpose_mul :
    let M : Matrix (SimpleClass (Center C)) (Fin n) ℕ := fun b i => restrictionCoeff K (Center.forget C) (e i) b
    (categoryTable K e).restrictionGram = M.transpose * M := by
  intro M
  ext i j
  exact (restriction_gram_numbered K e i j).symm

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
/-- The central tensor unit contributes precisely the basis row of the ordinary tensor unit. -/
theorem restrictionCoeff_centerUnit (i : Fin n) :
    restrictionCoeff K (Center.forget C) (e i) (fusionUnitClass K) =
      if e i = fusionUnitClass K then 1 else 0 := by
  let f := (Center.forget C).mapIso (fusionUnitClassRepIso (C := Center C) K)
  have h := (Linear.homCongr K (Iso.refl (e i).rep) f).finrank_eq
  change _ = Module.finrank K ((e i).rep ⟶ 𝟙_ C) at h
  rw [← (Linear.homCongr K (Iso.refl (e i).rep) (fusionUnitClassRepIso (C:=C) K)).finrank_eq] at h
  exact h.trans (simpleClass_hom_finrank K _ _)

end Category



/-- Each entry of a specified induction row is bounded by the square root
of its column's Gram diagonal. A positive entry in column u also gives a
bound from the mixed entry with u, even when the unit column has multiplicities. -/
theorem gram_row_bounds {I J : Type*} [Fintype I] (M : Matrix I J ℕ)
    (b : I) (u i : J) (pos : 0 < M b u) :
    M b i ^ 2 ≤ (M.transpose * M) i i ∧ M b i ≤ (M.transpose * M) u i := by
  have part (j k : J) : M b j * M b k ≤ (M.transpose * M) j k :=
    Finset.single_le_sum (f := fun a => M a j * M a k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  exact ⟨by simpa only [sq] using part i i, (Nat.le_mul_of_pos_left _ pos).trans (part u i)⟩

attribute [local instance] FusionCenter.centerRigid
variable {n : ℕ} {t : FusionTable n} {u : Fin n} {d : Fin n → Fin n} {h : t.Laws u d}

/-- Any finite list of distinct central simples supplies simultaneous rows of the
restriction Gram factor, in the numbering carried by the realization. -/
theorem Realization.prescribedRows_test {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (Q : Realization K h) {k : ℕ} (b : Fin k ↪ SimpleClass (Center Q.C)) :
    natGramFactorTestWithRows t.restrictionGram (fun a i =>
      FusionCenter.restrictionCoeff K (Center.forget Q.C) (Q.identification.indices i) (b a)) = true := by
  let := Fintype.ofEquiv (Fin n) Q.identification.indices
  let := fusionCategory_center K Q.C
  let : Finite (SimpleClass (Center Q.C)) := FiniteAbelianCategory.finite_simples (k := K)
  let := Fintype.ofFinite (SimpleClass (Center Q.C))
  let M : Matrix (SimpleClass (Center Q.C)) (Fin n) ℕ := fun a i =>
    FusionCenter.restrictionCoeff K (Center.forget Q.C) (Q.identification.indices i) a
  have gram : t.restrictionGram = (Matrix.transpose M) * M :=
    (congrArg restrictionGram Q.categoryTable_indices).symm.trans
      (restrictionGram_eq_transpose_mul K Q.identification.indices)
  exact (congrArg (fun G => natGramFactorTestWithRows G (fun a => M (b a))) gram).trans
    (natGramFactorTestWithRows_of_gram M b)

/-- A categorification over an algebraically closed field of characteristic zero
supplies a nonnegative integral Gram factor with a distinguished unit row.
Failure of this condition obstructs categorification in every rank. -/
theorem Realization.exists_restrictionGram_factor {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (Q : Realization K h) : ∃ m : ℕ, ∃ M : Matrix (Fin m) (Fin n) ℕ, ∃ b : Fin m,
      t.restrictionGram = M.transpose * M ∧ ∀ i, M b i = if i = u then 1 else 0 := by
  let e₀ := Q.identification.indices
  let := Fintype.ofEquiv (Fin n) e₀
  obtain ⟨π,matchTable⟩ := (categorification_iff_isomorphic K e₀ h).mp ⟨Q.identification⟩
  let e := π.trans e₀
  have match' : t = categoryTable K e := funext fun i => funext fun j => funext fun k => matchTable i j k
  let u' := e.symm (fusionUnitClass K)
  have unit : u = u' := by
    by_contra ne
    have left := h.leftUnit u' u'
    rw [match'] at left
    have right := (categoryTable_laws K e).rightUnit u u'
    simp only [ite_true] at left
    simp [ne] at right
    change categoryTable K e u u' u' = 0 at right
    exact Nat.one_ne_zero (left.symm.trans right)
  let := fusionCategory_center K Q.C
  let : Finite (SimpleClass (Center Q.C)) := FiniteAbelianCategory.finite_simples (k:=K)
  let := Fintype.ofFinite (SimpleClass (Center Q.C))
  let z := Fintype.equivFin (SimpleClass (Center Q.C))
  let M (a : Fin _) (i : Fin n) := FusionCenter.restrictionCoeff K (Center.forget Q.C) (e i) (z.symm a)
  refine ⟨_, M, z (fusionUnitClass K), ?_, ?_⟩
  · ext i j
    refine (congrArg (fun t : FusionTable n => t.restrictionGram i j) match').trans ?_
    rw [restrictionGram_eq_transpose_mul]
    exact (z.symm.sum_comp (fun b => FusionCenter.restrictionCoeff K (Center.forget Q.C) (e i) b *
      FusionCenter.restrictionCoeff K (Center.forget Q.C) (e j) b)).symm
  · intro i
    change FusionCenter.restrictionCoeff K _ _ (z.symm (z _)) = _
    rw [z.symm_apply_apply,restrictionCoeff_centerUnit K e]
    have same : e i = fusionUnitClass K ↔ i = u := by
      calc
        e i = fusionUnitClass K ↔ i = u' := by
          constructor
          · intro hi
            exact e.injective (hi.trans (e.apply_symm_apply _).symm)
          · intro hi
            exact (congrArg e hi).trans (e.apply_symm_apply _)
        _ ↔ i = u := congrArg (i = ·) unit.symm |>.to_iff
    simp only [same]

/-- Delete the row of the central tensor unit before testing for a
nonnegative integral Gram decomposition. This strengthens the test on
the whole matrix since the distinguished row is compulsory. -/
def unitResidualGram {n : ℕ} (t : FusionTable n) (u : Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => t.restrictionGram i j - (if i = u ∧ j = u then 1 else 0)

/-- Remove a specified unit row while retaining all other row labels. -/
theorem unitResidualGram_eq_erase {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I (Fin n) ℕ} {b : I} (gram : t.restrictionGram = M.transpose * M)
    (row : ∀ i, M b i = if i = u then 1 else 0) (i j : Fin n) :
    t.unitResidualGram u i j = ∑ a ∈ Finset.univ.erase b, M a i * M a j := by
  change t.restrictionGram i j - _ = _
  rw [gram, Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  simp only [Matrix.transpose_apply, row]
  by_cases hi : i = u <;> by_cases hj : j = u <;> simp [hi,hj]

/-- Failure of the finite residual Gram test rules out every realization
over an algebraically closed field of characteristic zero. -/
theorem Realization.unitResidualGram_test {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (Q : Realization K h) : natGramFactorTest (t.unitResidualGram u) = true := by
  obtain ⟨m,M,b,gram,row⟩ := Q.exists_restrictionGram_factor
  let A : Matrix (Fin m) (Fin n) ℕ := fun a i => if a = b then 0 else M a i
  apply (natGramFactorTest_iff _).mpr
  refine ⟨m,A,Matrix.ext fun i j => ?_⟩
  have rest : ∑ a ∈ (Finset.univ.erase b), A a i * A a j =
      ∑ a ∈ (Finset.univ.erase b), M a i * M a j :=
    Finset.sum_congr rfl fun a ha => by simp [A,(Finset.mem_erase.mp ha).1]
  rw [unitResidualGram_eq_erase gram row, Matrix.mul_apply,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  simp only [Matrix.transpose_apply, rest]
  simp [A]

end CatLib.FusionTable
