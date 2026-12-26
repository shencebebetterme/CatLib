/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:03:25 +08:00
-/
module
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Functor.Equivalence.Laws

public import CatLib.FusionCategory.Fermionic.OddLine
public import CatLib.Models.GradedVec.Scalar.Reconstruction
public import CatLib.TensorCategory.SlightlyDegenerate
import CatLib.Models.GradedVec.Scalar.SimpleFamily
import CatLib.Models.GradedVec.Scalar.SuperLine

/-! # Super vector spaces and slight degeneracy

The category of representations of the parity group with Koszul symmetry
and the category of homogeneous matrices have the same two simple objects,
with the same negative self-crossing on the odd line. This comparison uses
the braiding, including its sign, and does not choose a pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory CatLib.TensorCategory.VecG groupCohomology
set_option backward.isDefEq.respectTransparency false

/-- The odd representation goes to the degree-one simple of the matrix model. -/
theorem superVecEquivalenceOnOdd :
    ∃ E : LinearBraidedEquivalence ℂ (SVec ℂ) (CatLib.TensorCategory.SuperVec ℂ).1,
      Nonempty (E.equiv.functor.obj (SVec.oddLine ℂ) ≅
        single ℂ (AbelianThreeCocycle.associator (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2))) := by
  let ω := AbelianThreeCocycle.associator (sVecCocycle ℂ)
  let := AdmitsFusion.withDuals ℂ (CatLib.TensorCategory.VecG ℂ ω)
  let := BraidedFusionCategory.ofExisting ℂ (CatLib.TensorCategory.VecG ℂ ω)
  let d := Multiplicative.ofAdd (1 : ZMod 2)
  have f : IsFermion (single ℂ ω d) :=
    ⟨by
      have m := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) d d
      rw [show d * d = 1 by decide] at m
      exact m, braiding_single_sVec ℂ⟩
  refine f.sVecEquivalenceOnOdd (fun X h => ?_)
  obtain ⟨g,e,_⟩ := existsUnique_iso_single_of_simple ω X h
  have pair : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = d := by decide
  rcases pair g with rfl|rfl
  · exact Or.inl e
  · exact Or.inr e

/-- Identify the representation and homogeneous matrix models of sVec. -/
theorem superVecEquivalence :
    Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) (CatLib.TensorCategory.SuperVec ℂ).1) :=
  superVecEquivalenceOnOdd.nonempty

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A specified CatLib embedding identifies its domain with the whole
Müger center, including the zero object and nonsimple sums. -/
def superCenterEquivalence (s : SuperCenter ℂ C) :
    LinearBraidedEquivalence ℂ (SVec ℂ) (CatLib.mugerCenter C).FullSubcategory := by
  let P := CatLib.mugerCenter C
  have h (X) : P (s.F.obj X) :=
    mugerCenter_iff.mpr ((s.transparent _).mp (s.F.obj_mem_essImage X))
  let j := s.toLinearBraidedEmbedding.restrict P h
  let := j.ff.full
  let := j.ff.faithful
  have : j.F.EssSurj := ⟨fun W =>
    (s.toLinearBraidedEmbedding.restrict_essImage P h W).mpr
      ((s.transparent W.obj).mpr (mugerCenter_iff.mp W.property))⟩
  let : j.F.IsEquivalence := {}
  exact { equiv := j.F.asEquivalence, additive := j.additive, linear := j.linear,
          braided := j.braided }

/-- The existence of a specified super center and the matrix formulation
of slight degeneracy are equivalent on the original category. -/
theorem slightlyDegenerate_iff :
    letI := AdmitsFusion.ofExisting ℂ C
    CatLib.TensorCategory.IsSlightlyDegenerate ℂ C ↔ IsSlightlyDegenerate ℂ C := by
  let := AdmitsFusion.ofExisting ℂ C
  let P := CatLib.mugerCenter C
  obtain ⟨E⟩ := superVecEquivalence
  rw [CatLib.TensorCategory.IsSlightlyDegenerate, TensorCategory.isBraidedEquivalent_iff_nonempty]
  constructor
  · rintro ⟨e⟩
    let a := E.trans e.symm
    let F := a.equiv.functor
    let j : LinearBraidedEmbedding ℂ (SVec ℂ) C :=
      { F := F ⋙ P.ι, ff := a.equiv.fullyFaithfulFunctor.comp P.fullyFaithfulι }
    refine ⟨{ j with transparent := fun W => ?_ }⟩
    constructor
    · rintro ⟨V,⟨t⟩⟩ Z
      exact ((mugerCenter_iff.mp (F.obj V).property Z).symm.of_mono_right t.inv).symm
    · intro h
      let X : P.FullSubcategory := ⟨W,mugerCenter_iff.mpr h⟩
      exact ⟨F.objPreimage X,⟨P.ι.mapIso (F.objObjPreimageIso X)⟩⟩
  · rintro ⟨s⟩
    exact ⟨(superCenterEquivalence s).symm.trans E⟩

end CatLib.QuantumTopology
