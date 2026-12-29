/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:09:10 +08:00
-/
module

public import CatLib.Modular.JointRealization
public import CatLib.Modular.RealizationObstruction
public import CatLib.Modular.Verlinde
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
import CatLib.Modular.CategoricalDimensionQuotient
import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Obstructions on matrices without a proposed integral row ring

The inverse Verlinde formula reads off the only possible multiplicities
from the first matrix. These must be nonnegative integers. Combining
them with the proposed diagonal gives indicator tests that require
neither a choice of duality permutation nor categorification data.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Candidate multiplicity from a raw S-matrix and vacuum label. -/
def matrixMultiplicity (u : I) (S : Matrix I I K) (i j m : I) : K :=
  ∑ a, S i a * S j a / S u a * S⁻¹ a m

theorem matrixMultiplicity_eq (D : ModularDatum K I) (i j m : I) :
    matrixMultiplicity D.vacuum D.S i j m = (D.based.coeff i j m : K) :=
  (D.verlinde_inverse i j m).symm

variable {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

section Categorical
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (f : I ≃ SimpleClass C)
    (hu : f u = fusionUnitClass ℂ) (hs : ∀ i j, r.sMatrix ℂ (f i) (f j) = S i j)
include hm hu hs

/-- For any realization the raw multiplicity equals the tensor multiplicity. -/
theorem matrixMultiplicity_of_realization (i j m : I) :
    matrixMultiplicity u S i j m = (categoryRule ℂ C (f i) (f j) (f m) : ℂ) := by
  classical
  let := Fintype.ofEquiv I f
  let D := (modularDatumOfRibbon ℂ r hm).reindex f
  let Q : D.Categorification C := (categorificationOfRibbon ℂ r hm).reindex f
  have hv : D.vacuum = u := f.symm_apply_eq.mpr hu.symm
  have hS : D.S = S := Matrix.ext hs
  rw [← hv, ← hS, matrixMultiplicity_eq, ModularDimension.coeff_eq_multiplicity Q]
  exact Int.cast_natCast _

/-- Recognize a prescribed table by equations with entries of S alone. -/
theorem matrixMultiplicity_iff_table {n : ℕ} (e : Fin n ≃ I) (N : FusionTable n) :
    (∀ i j m, matrixMultiplicity u S (e i) (e j) (e m) = (N i j m : ℂ)) ↔
      categoryTable ℂ (e.trans f) = N := by
  rw [show categoryTable ℂ (e.trans f) = N ↔
      ∀ i j m, categoryRule ℂ C (f (e i)) (f (e j)) (f (e m)) = N i j m from
    ⟨fun h i j m => congrFun (congrFun (congrFun h i) j) m,fun h => funext fun i =>
      funext fun j => funext (h i j)⟩]
  simp only [matrixMultiplicity_of_realization r hm f hu hs, Nat.cast_inj]

end Categorical

namespace JointRealizable
variable (h : JointRealizable u S T)
include h

omit [Fintype I] [DecidableEq I] in
theorem diagonal_finite_order (i : I) : IsOfFinOrder (T i) := by
  obtain ⟨C,c,b,r,f,_,_,_,ht⟩ := h
  let := SimpleClass.fintype ℂ C
  have ht' := twistScalar_isOfFinOrder ℂ r (f i) (Vafa.simpleTwist_isOfFinOrder ℂ r (f i))
  rw [ht] at ht'
  obtain ⟨n,hn,hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ht'
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  rwa [inv_pow, inv_eq_one] at hp

theorem multiplicities :
    ∃ N : I → I → I → ℕ, ∀ i j m, matrixMultiplicity u S i j m = (N i j m : ℂ) := by
  obtain ⟨C,c,b,r,f,hm,hu,hs,_⟩ := h
  exact ⟨fun i j m => categoryRule ℂ C (f i) (f j) (f m),
    matrixMultiplicity_of_realization r hm f hu hs⟩

/-- The higher arithmetic and second-indicator obstructions expressed
entirely in terms of the raw pair and the coefficients read from S. -/
theorem indicator_tests {N : I → I → I → ℕ}
    (hN : ∀ i j m, matrixMultiplicity u S i j m = (N i j m : ℂ)) :
    let ν := fun n a => ModularData.bantaySum N (S u) (fun i => (T i)⁻¹) n a /
      ∑ i, S u i ^ 2
    (∀ a n, IsIntegral ℤ (ν (n+1) a) ∧ ν (n+1) a ∈ indicatorValueField ℂ (n+1)) ∧
      ∀ a, ν 2 a ^ 2 = (N a a u : ℂ) := by
  obtain ⟨D,rfl,rfl,hT,hr⟩ := (jointRealizable_iff _ _ _).mp h
  have he (i j m) : D.based.coeff i j m = (N i j m : ℤ) := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_natCast, ← matrixMultiplicity_eq]
    exact hN _ _ _
  have ht : (fun i => (T i)⁻¹) = fun i => ((D.T i)⁻¹ : ℂˣ).val := by
    funext i
    rw [Units.val_inv_eq_inv_val, hT]
  have hn : N = fun i j m => (D.based.coeff i j m).toNat := by
    funext i j m
    rw [he, Int.toNat_natCast]
  rw [ht, hn]
  refine ⟨hr.indicator_cyclotomic, fun a => ?_⟩
  change D.indicator 2 a ^ 2 = _
  rw [hr.indicator_two_sq]
  have hu : D.based.coeff a a D.vacuum = if D.based.dual a = a then 1 else 0 := by
    change D.based.basis.coord D.vacuum _ = _
    rw [← D.based.tau_eq_unit_coord D.vacuum_basis, D.based.tau_mul]
    simp [eq_comm]
  simp only [hu]
  split <;> simp

end JointRealizable
end CatLib.ModularDatum
