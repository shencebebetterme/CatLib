/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:18:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LinkPlace
public import CatLib.FusionCategory.Frobenius.BraidValues

/-! # Reduction of word lattices to a braid expansion and high characters -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Contraction FusionCenter Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    [B : BraidedCategory P.Space] (cup cap : I → ℂˣ)

open NumberField
variable [Fintype (SimpleClass P.Space)] (r : RibbonStructure P.Space)
    (hm : r.IsModular ℂ)
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)

include hm in
theorem word_lattice_of_characters (δ : ℂ)
    (hd : (∑ i : SimpleClass P.Space, ribbonSimpleDimensionOver ℂ r i ^ 2) = δ)
    (ha : BraidExpansion ℂ r (VacuumArrows P cup cap))
    (hc : HighUnitBraidCharacters ℂ P.Space) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (t (a : ℂ) : ℝ) = v a) ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ (d : FusionTree I × FusionTree I → ℕ) (l : Lattice ℂ P.line d),
        WordLattice r.toBraidingTwist.toPivotal δ (moves P cup cap) t l := by
  apply word_lattice_of_links P cup cap r hm v δ hd
  exact integral_links_of_characters (k := ℂ) (C := P.Space) (R := VacuumArrows P cup cap) r ha hc

end CatLib.Frobenius.BraidCoordinates
