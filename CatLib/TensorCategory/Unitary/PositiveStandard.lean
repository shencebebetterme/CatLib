/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:04:48 +08:00
-/
module

public import CatLib.Modular.PositiveTwist
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.TensorCategory.Unitary.SimpleStandardSolution

/-! # Standard solutions for a positive ribbon

On a simple object, the two dagger closures multiply to the intrinsic
squared norm. For a standard solution their common value is positive,
so it agrees with the positive ribbon dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter DualitySolution
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]

/-- Every standard pairing on a simple object of positive ribbon
dimension `d` gives the ribbon trace by both dagger closures. -/
theorem DualitySolution.closures_of_positive_dimension [UnitaryFusionCategory C]
    [BraidedCategory C] {X Y : C} [Simple X] (p : ExactPairing X Y) (hs : IsStandard p)
    (r : RibbonStructure C) {d : ℝ} (hd : 0 < d) (hr : ribbonTrace ℂ r X (𝟙 X) = (d : ℂ))
    (f : X ⟶ X) :
    cupClosure p f = (r.trace f).asHom ∧ capClosure p f = (r.trace f).asHom := by
  have nz := (@exactPairing_maps_ne_zero C _ _ _ _ X Y p (id_nonzero X)).1
  obtain ⟨a,ha,cup⟩ := UnitaryFusionCategory.positive_length_sq p.coevaluation' nz
  have left : pairingTrace ℂ p (adjoint p) = (a : ℂ) :=
    (pairingTrace_eq_iff ℂ p (adjoint p) _).mpr cup
  have right : pairingTrace ℂ (adjoint p) p = (a : ℂ) := by
    rw [pairingTrace_eq_iff]
    have c : cupClosure p (𝟙 X) = (a : ℂ) • 𝟙 (𝟙_ C) := by simpa [cupClosure] using cup
    change dagger p.evaluation' ≫ p.evaluation' = (a : ℂ) • 𝟙 _
    simpa [capClosure] using (hs (𝟙 X)).symm.trans c
  let q := r.toBraidingTwist.toPivotal
  have balanced : Balanced (q.iso.app X) := by
    change q.dim X = leftQuantumTrace (rightAdjointMate (q.iso.inv.app X))
    exact (r.isSpherical X).trans (congrArg leftQuantumTrace
      (pivotal_dual_component q (Iso.ext (pivotal_unit_component q)) X))
  have sq : (a : ℂ) ^ 2 = (d : ℂ) ^ 2 := by
    rw [← hr, ribbonTrace_id_eq_pivotalDimension]
    change _ = quantumDimension ℂ (q.iso.app X).hom ^ 2
    rw [← squaredNorm_of_balanced ℂ balanced, ← pairingNorm_eq ℂ p (adjoint p),
      pairingNorm, left, right, pow_two]
  have realSq : a ^ 2 = d ^ 2 := by exact_mod_cast sq
  have e : a = d := by nlinarith
  apply closures_eq_ribbonTrace p r hs _ f
  have t := (TensorCategory.unitEndEquiv C ℂ).apply_symm_apply (r.trace (𝟙 X))
  change algebraMap ℂ (End (𝟙_ C)) (ribbonTrace ℂ r X (𝟙 X)) = r.trace (𝟙 X) at t
  rw [hr, ← e, Algebra.algebraMap_eq_smul_one] at t
  exact (show cupClosure p (𝟙 X) = (a : ℂ) • 𝟙 (𝟙_ C) by
    simpa [cupClosure] using cup).trans (congrArg End.asHom t)

/-- For the positive ribbon, each simple `X` has a standard pairing
with `Xᘁ` computing `r.trace f` for every endomorphism `f` of `X`. -/
theorem FusionCenter.PositiveRibbon.hasStandardSolutions [UnitaryBraidedFusionCategory C]
    {r : RibbonStructure C} (h : PositiveRibbon r) : r.HasStandardSolutions := by
  intro i
  obtain ⟨p,hs⟩ := exists_standard i.rep
  exact ⟨i.rep, i.repᘁ, ⟨Iso.refl _⟩, p, hs,
    closures_of_positive_dimension p hs r (fusionFPDim_rep_pos ℂ i) (h.dimension i.rep)⟩

end CatLib
