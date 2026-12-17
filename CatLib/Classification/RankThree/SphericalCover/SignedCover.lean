/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionRing.RankThree.NormalForms
public import CatLib.FusionCategory.Sphericalization.Dimension
public import CatLib.Classification.RankThree.Codegrees.CodegreeConjugacy

/-! # The six signed simple classes of the rank-three self-dual branch -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree

open CategoryTheory CategoryTheory.MonoidalCategory CatLib SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
  {k l m n : ℕ} (ht : categoryTable ℂ e = selfDualTable k l m n)

include e hu ht in
/-- The three unit coefficients on the diagonal of the self-dual table
identify all three simple classes with their categorical right duals. -/
theorem selfDualSimples_of_table : SelfDualSimples C := by
  intro i
  obtain ⟨a, rfl⟩ := e.surjective i
  have h : fusionMultiplicity ℂ (e a).rep (e a).rep (fusionUnitClass (C := C) ℂ).rep = 1 := by
    rw [← hu]
    change categoryTable ℂ e a a 0 = 1
    rw [ht]
    fin_cases a <;> rfl
  have fixed : e a = fusionDualClass ℂ (e a) := by
    by_contra hn
    have eq := fusionMultiplicity_unit ℂ (e a) (e a)
    simp [hn,h] at eq
  let := simple_rightDual ℂ (e a).rep
  exact SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans fixed)

/-- A numbered self-dual rank-three fusion category has six signed simple
classes in its canonical abelian monoidal cover. -/
def signedSimpleClasses :
    let sd := selfDualSimples_of_table e hu ht
    letI := abelian sd
    Fin 3 × Bool ≃ SimpleClass (Cover sd) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl Bool) e).trans
    (simpleClasses (selfDualSimples_of_table e hu ht)))

section Field

open CatLib.RankTwo
open CatLib.SphericalCover (signScalar signedRepIso uniform uniform_component)
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] forgetMonoidal

omit [Fintype (SimpleClass C)] in
/-- Every spherical dimension in the cover differs by a sign from the dimension
of a chosen lift. -/
theorem signedDimension_mem (sd : SelfDualSimples C) (K : Subfield ℂ)
    (hd : ∀ i : SimpleClass C, quantumDimension ℂ (lift sd i.rep).1.hom ∈ K) (i : SimpleClass (Cover sd)) :
    pivotalDimension ℂ (coverPivotal sd) i.rep ∈ K := by
  let P := coverPivotal sd
  let j := comparison sd
  let : Abelian (SphericalCover (SphericalCover.fourthSquare j)) := abelian sd
  obtain ⟨⟨b,l⟩, rfl⟩ := (simpleClasses sd).surjective i
  have eq : pivotalDimension ℂ P ((simpleClasses sd) (b,l)).rep = pivotalDimension ℂ P (uniform j b l.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover sd)).symm
      (pivotalDimension_iso P (signedRepIso j b l))
  rw [eq, coverPivotal_dimension, uniform_component]
  change (FusionCenter.quantumDimensionLinear ℂ l.rep) (signScalar b • j.hom.app l.rep) ∈ K
  rw [map_smul]
  have base : (FusionCenter.quantumDimensionLinear ℂ l.rep) (j.hom.app l.rep) ∈ K := hd l
  cases b <;> simpa [signScalar] using base

/-- Every field containing the three canonical lifted dimensions contains
the Frobenius–Perron global dimension downstairs. This uses the six signed
simples upstairs and the central FP projector of the spherical cover. -/
theorem globalFPDim_mem_liftDimensionField (sd : SelfDualSimples C) (K : Subfield ℂ)
    (hd : ∀ i : SimpleClass C, quantumDimension ℂ (lift sd i.rep).1.hom ∈ K) :
    (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ K := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let P := coverPivotal sd
  obtain ⟨χ, hχ⟩ := exists_positive_grothendieck_character (C := Cover sd)
  have inK := globalFPDim_mem_sphericalDimensionField P (coverPivotal_spherical sd) χ hχ K (signedDimension_mem sd K hd)
  rw [globalFPDim_twice sd, Complex.ofReal_mul, Complex.ofReal_ofNat] at inK
  have two : (2 : ℂ) ∈ K := by exact_mod_cast natCast_mem K 2
  have div := K.div_mem inK two
  convert div using 1
  ring

end Field

end CatLib.RankThree
