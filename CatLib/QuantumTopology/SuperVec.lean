/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:03:25 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.OddLine
public import CatLib.QuantumTopology.Braided
public import CatLib.QuantumTopology.VecG
public import Canon.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.VecG.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.SuperLine

/-! # Super vector spaces and slight degeneracy

The category of representations of the parity group with Koszul symmetry
and the category of homogeneous matrices have the same two simple objects,
with the same negative self-crossing on the odd line. This comparison uses
the braiding, including its sign, and does not choose a pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory TensorCat.VecG groupCohomology
set_option backward.isDefEq.respectTransparency false

/-- The odd representation goes to the degree-one simple of the matrix model. -/
theorem superVecEquivalenceOnOdd :
    ∃ E : LinearBraidedEquivalence ℂ (SVec ℂ) (TensorCat.SuperVec ℂ).1,
      Nonempty (E.equiv.functor.obj (SVec.oddLine ℂ) ≅
        single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2))) := by
  let ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)
  let := fusion ℂ (TensorCat.VecG ℂ ω)
  let := BraidedFusionCategory.ofExisting ℂ (TensorCat.VecG ℂ ω)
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
    Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) (TensorCat.SuperVec ℂ).1) :=
  superVecEquivalenceOnOdd.nonempty

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A specified CatLib embedding identifies its domain with the whole
Müger center, including the zero object and nonsimple sums. -/
def superCenterEquivalence (s : SuperCenter ℂ C) :
    LinearBraidedEquivalence ℂ (SVec ℂ) (TensorCat.mugerCenter C).FullSubcategory := by
  let P := TensorCat.mugerCenter C
  have h (X) : P (s.F.obj X) :=
    (mugerCenter_iff _).mpr ((s.transparent _).mp (s.F.obj_mem_essImage X))
  let j := s.toLinearBraidedEmbedding.restrict P h
  let := j.ff.full
  let := j.ff.faithful
  have : j.F.EssSurj := ⟨fun W =>
    (s.toLinearBraidedEmbedding.restrict_essImage P h W).mpr
      ((s.transparent W.obj).mpr ((mugerCenter_iff _).mp W.property))⟩
  let : j.F.IsEquivalence := {}
  exact { equiv := j.F.asEquivalence, additive := j.additive, linear := j.linear,
          braided := j.braided }

/-- The existence of a specified super center and the matrix formulation
of slight degeneracy are equivalent on the original category. -/
theorem slightlyDegenerate_iff :
    letI := isFusion ℂ C
    TensorCat.IsSlightlyDegenerate ℂ C ↔ IsSlightlyDegenerate ℂ C := by
  let := isFusion ℂ C
  let P := TensorCat.mugerCenter C
  obtain ⟨E⟩ := superVecEquivalence
  rw [TensorCat.IsSlightlyDegenerate, braided_iff]
  constructor
  · rintro ⟨e⟩
    let a := E.trans e.symm
    let F := a.equiv.functor
    let j : LinearBraidedEmbedding ℂ (SVec ℂ) C :=
      { F := F ⋙ P.ι, ff := a.equiv.fullyFaithfulFunctor.comp P.fullyFaithfulι }
    refine ⟨{ j with transparent := fun W => ?_ }⟩
    constructor
    · rintro ⟨V,⟨t⟩⟩ Z
      exact (((mugerCenter_iff _).mp (F.obj V).property Z).symm.of_mono_right t.inv).symm
    · intro h
      let X : P.FullSubcategory := ⟨W,(mugerCenter_iff _).mpr h⟩
      exact ⟨F.objPreimage X,⟨P.ι.mapIso (F.objObjPreimageIso X)⟩⟩
  · rintro ⟨s⟩
    exact ⟨(superCenterEquivalence s).symm.trans E⟩

end CatLib.QuantumTopology
