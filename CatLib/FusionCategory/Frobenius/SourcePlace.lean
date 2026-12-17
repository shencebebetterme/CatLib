/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:29:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterPlace
public import CatLib.FusionCategory.Frobenius.PresentedMoves
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # A simultaneous source norm from a braid expansion and high characters -/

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

def presentations : Presentations ℂ P.line :=
  Presentations.ofCover (k := ℂ) (L := P.line) (labels P).surjective

include hm in
theorem source_norm_of_characters (δ : ℂ)
    (hd : (∑ i : SimpleClass P.Space, ribbonSimpleDimensionOver ℂ r i ^ 2) = δ)
    (ha : BraidExpansion ℂ r (VacuumArrows P cup cap))
    (hc : HighUnitBraidCharacters ℂ P.Space) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (t (a : ℂ) : ℝ) = v a) ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ n : SourceNorm ((presentations P).pivot r.toBraidingTwist.toPivotal) t,
        (presentations P).Supports (moves P cup cap) δ n := by
  obtain ⟨t,ht,hn,hs,hu,d,l,h⟩ := word_lattice_of_characters P cup cap r hm v δ hd ha hc
  have hδ : δ ≠ 0 := hd ▸ ribbonGlobalDimension_ne_zero_over ℂ r hm
  have hi : t δ ≤ 1 := by
    rw [← hd]
    exact Expansion.integral_le hn (IsIntegral.sum _ fun i _ =>
      (pivotalDimension_isIntegral ℂ _ i.rep).pow 2)
  exact ⟨t,ht,hn,hs,hu,_,(presentations P).supports hn hδ hi h⟩

end CatLib.Frobenius.BraidCoordinates
