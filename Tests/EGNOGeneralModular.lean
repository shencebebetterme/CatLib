/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:20:18 +08:00
-/
import CatLib.Modular.GaussSumTorsion
import CatLib.Modular.NormalizedRibbon
import CatLib.Modular.DatumArithmetic
import CatLib.Modular.SphericalClassEquation
import CatLib.RepresentationTheory.ClassOperators

/-! # EGNO §§8.13–20 and 9.3 over the ground field -/

open CategoryTheory CatLib CatLib.FusionCenter
open scoped Classical MatrixGroups

-- Both simple dimension APIs reduce to the ribbon-induced pivotal dimension.
example {k C : Type*} [Field k] [Category* C] [FusionCategory k C] [BraidedCategory C]
    (r : RibbonStructure C) (i : SimpleClass C) :
    ribbonSimpleDimensionOver k r i = pivotalDimension k r.toBraidingTwist.toPivotal i.rep := rfl

example {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (i : SimpleClass C) :
    ribbonSimpleDimension r i = ribbonSimpleDimensionOver ℂ r i := rfl

section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular k)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ a : L, d a ^ 2

-- The diagonalization gives the spectrum and its full multiplicity data.
example (i : L) :
    spectrum k ((Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep)) =
      Set.range fun a => S a i / d a :=
  fusionMatrix_spectrum_over k r hm i

example (i : L) :
    ((Nat.castRingHom k).mapMatrix (fusionMatrix k i.rep)).charpoly =
      ∏ a : L, (Polynomial.X - Polynomial.C (S a i / d a)) :=
  fusionMatrix_charpoly_over k r hm i

example : Function.Injective (hopfLinkCharacterOver k r) :=
  hopfLinkCharacterOver_injective_of_isModular k r hm

example {δ : k} (hδ : δ ^ 2 = D) (i j m : L) :
    (fusionMultiplicity k i.rep j.rep m.rep : k) =
      ∑ a : L, S i a / δ * (S j a / δ) * (S (fusionDualClass k m) a / δ) /
        (S (fusionUnitClass k) a / δ) :=
  categorical_verlinde_normalized_over k r hm hδ i j m

-- These tests deliberately have no characteristic restriction.
example (i j m : L) :
    D * (fusionMultiplicity k i.rep j.rep m.rep : k) =
      ∑ a : L, S a i * S a j * S a (fusionDualClass k m) / d a :=
  categorical_verlinde_over k r hm i j m

example : positiveGaussSum k r * negativeGaussSum k r = D :=
  positive_mul_negativeGaussSum k r hm

example {z : k} (hz : z ^ 2 = D) : IsOfFinOrder (positiveGaussSum k r / z) :=
  normalizedGaussSum_isOfFinOrder k r hm hz

example : IsUnit (normalizedRibbonMatrix k r) :=
  (normalizedRibbonMatrix_isUnit_iff k r).mpr hm

example : ∃ ρ : SL(2, ℤ) →* PGL(L, k),
    ρ ModularGroup.S = Matrix.ProjGenLinGroup.mk (isUnit_sMatrix_over k r hm).unit ∧
    ρ ModularGroup.T = Matrix.ProjGenLinGroup.mk (ribbonTranslationGLOver k r) :=
  exists_ribbonProjectiveRepresentation_over k r hm

-- No modularity assumption is available in this example.
example [CharZero k] (X : C) [Simple X] : IsIntegral ℤ (D / ribbonTrace k r X (𝟙 X)) :=
  ribbonDimension_div_simple k r X
end

section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (M : ModularDatum K I)

example (i : I) : IsIntegral ℤ ((∑ a, M.S M.vacuum a ^ 2) / M.S M.vacuum i ^ 2) :=
  M.codegree_isIntegral i

example (σ : integralClosure ℤ K →+* ℂ) (z : ℂ) (hz : z ^ 2 = σ M.integralGlobalDimension) :
    Matrix.of (fun i j => σ (M.integralEntry i j) / z) ∈ Matrix.unitaryGroup I ℂ :=
  M.normalized_totallyUnitary σ hz
end

example {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    [ρ.IsIrreducible] : Module.finrank k V ∣ Fintype.card G :=
  FiniteGroupCharacter.characterDegreeDividesOrder ρ

#print axioms CatLib.FusionCenter.categorical_verlinde_over
#print axioms CatLib.FusionCenter.exists_ribbonProjectiveRepresentation_over
#print axioms CatLib.FusionCenter.normalizedGaussSum_isOfFinOrder
#print axioms CatLib.ModularDatum.normalized_totallyUnitary
#print axioms CatLib.FusionCenter.ribbonDimension_div_simple
#print axioms CatLib.FusionCenter.sphericalClassEquation
#print axioms CatLib.FusionCenter.sphericalClass_divisibility
#print axioms CatLib.FiniteGroupCharacter.characterDegreeDividesOrder
