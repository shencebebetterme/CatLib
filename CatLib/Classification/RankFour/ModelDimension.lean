/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Polynomial
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.Models.RankFour.Invariants
public import CatLib.Models.RankFour.CasimirFactors

/-! # Matching the categorical dimensions to the factors on Table 1

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, Table 1 (v2).
-/
@[expose] public section
namespace CatLib.RankFour.ModelDimension
open CatLib.RankFour.Census CategoryTheory Polynomial

private def expanded : Model → Coefficients
  | .kleinFour => ⟨-16,96,-256,256⟩
  | .fibonacciTimesC2 => ⟨-20,140,-400,400⟩
  | .repD10 => ⟨-22,165,-500,500⟩
  | .adjointSU2Level6 => ⟨-24,176,-512,512⟩
  | .fibonacciSquared => ⟨-25,200,-625,625⟩
  | .adjointSU2Level7 => ⟨-30,243,-729,729⟩
  | .cyclicFour => ⟨-16,96,-256,256⟩
  | .tambaraYamagamiC3 => ⟨-18,117,-324,324⟩
  | .evenPartSPrime => ⟨-24,176,-512,512⟩
  | .evenPart2D2 => ⟨-48,416,-1280,1280⟩
  | .haagerupH1 => ⟨-45,360,-1053,1053⟩
  | .repA4 => ⟨-22,153,-432,432⟩
  | .adjointE8 => ⟨-45,375,-1125,1125⟩
  | .nearGroupC3Three => ⟨-27,198,-567,567⟩
  | .nearGroupC3Six => ⟨-54,441,-1296,1296⟩

set_option maxRecDepth 10000 in
theorem model_charpoly (m : Model) : m.table.codegreeMatrix.charpoly=polynomial m := by
  have cert : coefficients m.table.codegreeMatrix=expanded m := by cases m <;> decide +kernel
  rw [←coefficients_polynomial,cert]
  cases m <;> simp [expanded,Coefficients.polynomial,polynomial,principal,quadratic,linear,
    complements,multiplicity] <;> ring

/-- A diagonal entry of the Casimir already separates the Perron root
from every complementary integer on the listed models. -/
theorem complementMax_lt (m : Model) : (complementMax m:ℝ)<m.table.globalFPDim := by
  have cert : ∃ j, complementMax m < ∑ i, ∑ k, (m.table i j k)^2 := by
    cases m <;> decide +kernel
  obtain ⟨j,h⟩ := cert
  exact lt_of_lt_of_le (by exact_mod_cast h) (m.table_laws.casimir_diagonal_le j)

/-- The factorization and its strict separation apply to the actual
category associated to a based row, for every choice of double-dual isomorphisms. -/
theorem represented_dimension_data {C : Type*} [Category* C] [FusionCategory ℂ C]
    (m : Model) (rep : m.Represents C) (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    let E := categoricalDimOfIso ℂ s
    let D := fusionGlobalFPDim (C:=C) ℂ
    aeval E (polynomial m)=0 ∧ aeval (D:ℂ) (polynomial m)=0 ∧
      (complementMax m:ℝ)<D ∧ IsIntegral ℤ (E/(D:ℂ)) := by
  obtain ⟨f,tab⟩ := rep.numbering
  let := Fintype.ofEquiv (Fin 4) f
  obtain ⟨hE,hD,intr⟩ := category_dimension_roots f s p hs
  rw [tab,model_charpoly] at hE hD
  exact ⟨hE,hD,(complementMax_lt m).trans_eq rep.globalFPDim_eq.symm,intr⟩

end CatLib.RankFour.ModelDimension
