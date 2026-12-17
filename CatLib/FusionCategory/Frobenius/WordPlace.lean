/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:36:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordLattice
public import CatLib.FusionCategory.Frobenius.StageWords
public import CatLib.FusionCategory.Frobenius.SphericalPlace

/-! # Word norms at a finite place from the contraction inequalities

This is the finite-place form of the reduction of Lemma 5.1 to
Lemma 5.2 on tensor words in the graded presentation. The absolute
value can be made spherically complete and surjective while retaining
the value of the specified trace scale.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    (B : J → BraidedCategory P.Space)
    [Finite J] (cup cap : I → ℂˣ)
    {d : FusionTree I × FusionTree I → ℕ} (base : Lattice ℂ P.line d)
    (p : PivotalStructure P.Space) (δ : ℂ)

open NumberField
variable {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)

theorem word_lattice_at_place (hδ : δ ≠ 0) (w : AbsoluteValue ℂ ℝ≥0)
    (hw : ∀ a : K, (w (a : ℂ) : ℝ) = v a)
    (hc : LocalTensor.ContractionBounds (wordTensors P B cup cap base p δ) w) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (t (a : ℂ) : ℝ) = v a) ∧ t δ = w δ ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ l : Lattice ℂ P.line d, WordLattice p δ (structuralArrows P B cup cap) t l := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable
  obtain ⟨r,hr,hw'⟩ := residue_prime_of_finitePlace v w hw
  let Z := insert δ (Set.range fun a : K => (a : ℂ))
  have hZ : Z.Countable := (Set.countable_range _).insert δ
  obtain ⟨t,ht,hn,hs,hu,g,hg⟩ := simultaneous_words P B cup cap base p δ hδ
    (nonarchimedean_of_finitePlace v w hw) hr hw' hc Z hZ
  refine ⟨t,?_,ht _ (Set.mem_insert _ _),hn,hs,hu,base.move g,?_⟩
  · intro a
    rw [ht _ (Set.mem_insert_of_mem _ (Set.mem_range_self a)),hw]
  · exact word_lattice base p δ _ t hn hδ g hg

theorem exists_word_lattice (hδ : δ ≠ 0)
    (hc : ∀ w : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (w (a : ℂ) : ℝ) = v a) →
      LocalTensor.ContractionBounds (wordTensors P B cup cap base p δ) w) :
    ∃ t : AbsoluteValue ℂ ℝ≥0, (∀ a : K, (t (a : ℂ) : ℝ) = v a) ∧
      IsNonarchimedean t ∧ HasSphericalCompleteness t ∧ Function.Surjective t ∧
      ∃ l : Lattice ℂ P.line d, WordLattice p δ (structuralArrows P B cup cap) t l := by
  obtain ⟨w,hw⟩ := exists_absoluteValue_of_finitePlace K v
  obtain ⟨t,ht,_,h⟩ := word_lattice_at_place P B cup cap base p δ v hδ w hw (hc w hw)
  exact ⟨t,ht,h⟩

end CatLib.Frobenius.BraidCoordinates
