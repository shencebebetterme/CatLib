/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:15:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumArrows
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # Integral closed ribbon values give simultaneous word lattices

The value of the modular global dimension is the uniform defect
in the trace test. Both the positive and negative crossings are
included in the same lattice.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Contraction FusionCenter Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    [B : BraidedCategory P.Space] (cup cap : I → ℂˣ)

open NumberField
variable [Fintype (SimpleClass P.Space)] (r : RibbonStructure P.Space)
    (hm : r.IsModular ℂ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)

include hm in
theorem word_lattice_of_links (δ : ℂ)
    (hd : (∑ i : SimpleClass P.Space, ribbonSimpleDimensionOver ℂ r i ^ 2) = δ)
    (hl : IntegralLinks ℂ r.toBraidingTwist.toPivotal (VacuumArrows P cup cap)) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (t (a : ℂ) : ℝ) = v a) ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ (d : FusionTree I × FusionTree I → ℕ) (l : Lattice ℂ P.line d),
        WordLattice r.toBraidingTwist.toPivotal δ (moves P cup cap) t l := by
  obtain ⟨w,hw⟩ := exists_absoluteValue_of_finitePlace K v
  have h := nonarchimedean_of_finitePlace v w hw
  let d (j : FusionTree I × FusionTree I) :=
    Module.finrank ℂ (j.1.obj P.line ⟶ j.2.obj P.line)
  let a : Lattice ℂ P.line d := fun _ _ => Module.finBasis ℂ _
  have hδ : δ ≠ 0 := hd ▸ ribbonGlobalDimension_ne_zero_over ℂ r hm
  have hi : w δ ≤ 1 := by
    rw [← hd]
    exact Expansion.integral_le h (IsIntegral.sum _ fun i _ =>
      (pivotalDimension_isIntegral ℂ _ i.rep).pow 2)
  have hc := word_diagrams (L := P.line) (lineMark P) a (VacuumArrows P cup cap) w δ
    (moves P cup cap) r hm h hd hl (fixed_moves P cup cap _ w)
  obtain ⟨t,ht,_,hn,hs,hu,l,hl'⟩ := word_lattice_of_diagrams P (signs P) cup cap a
    r.toBraidingTwist.toPivotal δ v hδ w hw hi hc
  exact ⟨t,ht,hn,hs,hu,d,l,hl'⟩

end CatLib.Frobenius.BraidCoordinates
