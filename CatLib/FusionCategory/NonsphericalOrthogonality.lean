/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:47:49 +08:00
-/
module

public import CatLib.FusionCategory.NonsphericalNondegeneracy
public import CatLib.FusionCategory.Dimension.CategoricalUnit
import all CatLib.FusionCategory.Dimension.GlobalDimension

/-! # Orthogonality and global dimension in arbitrary characteristic (EGNO 8.20.16) -/

@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory
open scoped Classical
namespace CatLib.BraidedFusionTrace
open ClosedSimpleClasses FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
variable [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)
local notation "T" => (⊤ : ClosedSimpleClasses k C)

/-- If the full matrix is invertible, its independent rows cannot have a nonzero
linear relation with the squared norms as coefficients. This also works in positive characteristic. -/
theorem categoricalDim_ne_zero_of_normalizedSMatrix_isUnit (h : IsUnit (normalizedSMatrix ψ)) :
    categoricalDimOfIso k (fun i => ψ.app i.rep) ≠ 0 := by
  intro zero
  have z : (T).categoricalDim = 0 := (categoricalDim_top (fun i => ψ.app i.rep)).trans zero
  have relation : ∑ i : SimpleClass C, (squaredNormOfIso k (ψ.app i.rep)) • (normalizedSMatrix ψ).row i = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e := (T).weightedColumn_eq_ite ψ j
    rw [z, ite_self] at e
    exact (Fintype.sum_equiv (topLabelEquiv (k := k)) _ (fun i => (squaredNormOfIso k (ψ.app i.rep)) * normalizedS k ψ i.rep j.rep) (fun _ => rfl)).symm.trans e
  have li : LinearIndependent k (normalizedSMatrix ψ).row := Matrix.linearIndependent_row_iff_isUnit.mpr h
  have vanish := Fintype.linearIndependent_iff.mp li (fun i : SimpleClass C => squaredNormOfIso k (ψ.app i.rep)) relation (fusionUnitClass k)
  exact one_ne_zero ((unit_norm k _).symm.trans vanish)

/-- The pairing on the diagonal is the global dimension divided by the squared norm.
Distinct columns are orthogonal. This uses invertibility of the nonspherical matrix alone. -/
theorem normalizedS_orthogonality (h : IsUnit (normalizedSMatrix ψ)) (y z : SimpleClass C) :
    ∑ x : SimpleClass C, (squaredNormOfIso k (ψ.app x.rep)) * (normalizedS k ψ x.rep y.rep *
        normalizedS k ψ (fusionDualClass k x).rep z.rep) =
      if y = z then categoricalDimOfIso k (fun i => ψ.app i.rep) / (squaredNormOfIso k (ψ.app y.rep)) else 0 := by
  have nd := muger_of_normalizedSMatrix_isUnit ψ h
  have perp (a b : SimpleClass C) (ne : a ≠ b) : (T).columnPair ψ a.rep b.rep = 0 :=
    (T).columnPair_zero_of_different_components ψ _ _
      (fun orbit => ne ((component_eq_iff_of_muger nd a b).mp (((T).component_eq_iff a b).mpr orbit)))
  have form : (T).columnForm ψ (((T).restrictedSMatrix ψ).col y) (((T).restrictedSMatrix ψ).col z) =
      ∑ x : SimpleClass C, (squaredNormOfIso k (ψ.app x.rep)) * (normalizedS k ψ x.rep y.rep *
        normalizedS k ψ (fusionDualClass k x).rep z.rep) :=
    Fintype.sum_equiv (topLabelEquiv (k := k)) _ _ fun _ => rfl
  rw [← form, columnForm_apply]
  split_ifs with eq
  · subst z
    let a : (T).Label := ⟨y,True.intro⟩
    have total := (T).sum_columnPair ψ y
    rw [top_inf_eq, (isMugerNondegenerate_iff_centralizer_top k).mp nd, categoricalDim_trivial, one_mul,
      categoricalDim_top (fun i => ψ.app i.rep), Finset.sum_eq_single a] at total
    · have nz : squaredNormOfIso k (ψ.app y.rep) ≠ 0 := by
        rw [squaredNormOfIso_eq]
        exact mul_ne_zero (rightDim_ne_zero k ψ y.rep) (leftDim_ne_zero k ψ y.rep)
      exact (eq_div_iff nz).mpr ((mul_comm _ _).trans total)
    · intro b _ ne
      rw [perp y b.val (fun e => ne (Subtype.ext e.symm)), mul_zero]
    · simp
  · exact perp y z eq

/-- Taking the column paired with the unit recovers the weighted column sum
in the last assertion of the proposition. -/
theorem normalizedS_weighted_sum (h : IsUnit (normalizedSMatrix ψ)) (y : SimpleClass C) :
    ∑ x : SimpleClass C, squaredNormOfIso k (ψ.app x.rep) * normalizedS k ψ x.rep y.rep =
      if y = fusionUnitClass k then categoricalDimOfIso k (fun i => ψ.app i.rep) else 0 := by
  have unit (x : SimpleClass C) : normalizedS k ψ x.rep (fusionUnitClass k).rep = 1 :=
    normalizedS_eq_one_of_centralizes ψ _ _ (((T).centralizer.unit x.rep (fun _ _ => True.intro)).symm)
  have eq := normalizedS_orthogonality ψ h y (fusionUnitClass k)
  simp_rw [unit, mul_one] at eq
  rw [eq]
  split_ifs with hy
  · subst y
    rw [unit_norm k, div_one]
  · rfl

end CatLib.BraidedFusionTrace
