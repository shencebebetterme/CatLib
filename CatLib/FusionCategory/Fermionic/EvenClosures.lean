/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:51:48 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.EvenLevel
public import CatLib.FusionCategory.Fermionic.UnitaryBase

/-! # Unitary modular closures of PSU(2) at all levels 4m+2 -/
@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory FusionCenter Transitive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {k m : ℕ}

open Fermionic
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The Hilbert realization of the WZW category with its given braiding. -/
abbrev ambient (k : ℕ) : Witt.Model ℂ :=
  Witt.ofCategory ℂ (Hilbert k)
    ((unitaryModular k).ribbon.isModular_iff_isMugerNondegenerate.mp (unitaryModular k).modular)

/-- The even part in the actual level-k category is minimally extended by
the Hilbert model. Forgetting bases carries the inclusion to the even slice. -/
theorem ambient_extends (level : k = 4*m+2) :
    ∃ (B : SuperWitt.Model ℂ), Nonempty (LinearBraidedEquivalence ℂ (EvenPart k) B.C) ∧
      (∃ (_c : CStarCategory B.C) (_u : UnitaryMonoidalCategory B.C), UnitaryExtends B (ambient k)) := by
  obtain ⟨s⟩ := slight_even level
  let := BraidedFusionCategory.ofExisting ℂ (EvenPart k)
  let B : SuperWitt.Model ℂ := { C := EvenPart k, base := s }
  let j : LinearBraidedEmbedding ℂ B.C (SU2 k) :=
    { F := (adjoint k).property.ι, ff := (adjoint k).property.fullyFaithfulι }
  let e : LinearBraidedEquivalence ℂ (Hilbert k) (SU2 k) := {
    equiv := forgetBases k
    braided := (data k).hilbertEquivalence_braided }
  let a : LinearBraidedEmbedding ℂ (SU2 k) (ambient k).C :=
    { F := e.symm.equiv.functor, ff := e.symm.equiv.fullyFaithfulFunctor }
  have ext : Extends B (ambient k) := by
    refine ⟨j.trans a,(SuperWitt.isMinimalExtension_iff _).mpr ?_⟩
    exact (even_half (k := k) (by omega)).trans (fusionGlobalFPDim_equivalence ℂ e.symm.equiv)
  have u : HasUnitary (ambient k) :=
    ⟨(unitaryModular k).cstar,(unitaryModular k).unitaryMonoidal⟩
  have p : IsPseudoUnitary (ambient k).C :=
    pseudoUnitary_iff_positiveRibbon.mpr ⟨(unitaryModular k).ribbon,
      (unitaryModular k).unitaryRibbon.positive⟩
  obtain ⟨D,c,t,i,d⟩ := ext.unitary_base u p
  exact ⟨D,i,c,t,d⟩

/-- Bruillard et al., Theorem 3.16. Use the same unitary even sector
for all sixteen closures, obtained by successive diagonal Ising shifts. -/
theorem even_sixteen (level : k = 4*m+2) :
    ∃ (B : SuperWitt.Model ℂ) (_c : CStarCategory B.C) (_u : UnitaryMonoidalCategory B.C),
      Nonempty (LinearBraidedEquivalence ℂ (EvenPart k) B.C) ∧
      ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
        (∀ i, Witt.classOf (U i) = Witt.classOf (ambient k) + i.val • Witt.classOf Ising.model) ∧
        Function.Injective (fun i => Witt.classOf (U i)) := by
  obtain ⟨B,e,c,u,h⟩ := ambient_extends level
  exact ⟨B,c,u,e,h.sixteen⟩

end CatLib.SlTwo.SU2
