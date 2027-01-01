/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:21:12 +08:00
-/
import integrations.gln.LocalKummer
import integrations.gln.KummerKernels
import integrations.gln.WildRestrictions
import CatLib.FusionCategory.Frobenius.MarkedInertia.PrimitiveOn

/-! # Full tame inertia above a linear collision
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Specialization Arrangement Arrangement.Diagonal
open InertiaGroupOfValuation PuncturedLineFrobeniusOrbits RatFuncValuations
open RatFuncFinitePlaces RatFuncPlaceDegree RatFuncLinearPrimes Polynomial
namespace Line
variable {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {W : ClosureValuationSubring (RatFunc k)}

omit [Fact p.Prime] [CharP k p] in
theorem linear_uniformizer {c : k} (nz : c ≠ 0) :
    B.IsUnif (origin k) (algebraMap k[X] (RatFunc k) (C c * X)) := by
  apply (isUnif_iff _ _).mpr
  rw [map_mul,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X,← RatFunc.algebraMap_eq_C,
    FiniteField.valuation_algebraMap_eq_one _ _ nz,one_mul]
  simpa using wv_ue_X_sub_C_self (0:k)

omit [Fact p.Prime] [CharP k p] [Finite k] in
theorem poly_nonzero {f : k[X]} (nz : f ≠ 0) : poly k f ≠ 0 :=
  (_root_.map_ne_zero (algebraMap (RatFunc k) (Cl (RatFunc k)))).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr nz)

omit [Fact p.Prime] [CharP k p] in
theorem origin_small (hw : below W = (origin k).val) : W.valuation (poly k X) < 1 := by
  have e := (linear_uniformizer (k := k) one_ne_zero).1
  rw [map_one,one_mul,← hw,below,FunctionFieldLFunctionRoots₂.valuation_comap_algebraMap_lt_one_iff₂] at e
  exact e

theorem primitive_collision (hw : below W = (origin k).val) {c : k} (nz : c ≠ 0) :
    PrimitiveOn (InertiaGroupAt W) p (poly k (C c * X)) := by
  let b := algebraMap k[X] (RatFunc k) (C c * X)
  have nb : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr
    (mul_ne_zero (C_ne_zero.mpr nz) X_ne_zero)
  have hp := (Fact.out : p.Prime)
  apply primitive_on_of_moves (poly_nonzero (mul_ne_zero (C_ne_zero.mpr nz) X_ne_zero))
    (fun g _ => g.commutes b)
  · intro m _ cop g hg z h
    have : CharP (Cl (RatFunc k)) p := charP_of_injective_algebraMap
      (algebraMap (RatFunc k) _).injective p
    exact root_in (natCast_ne_zero_and_valuation_eq_one_of_not_dvd p hp W m cop).2 h
      (mem_inertiaGroupAt_iff.mp hg)
  intro m pos cop y hy
  obtain ⟨g,h,e⟩ := moves_root hp (ratFunc_isFunField k) hw nb
    (linear_uniformizer nz) pos cop hy
  exact ⟨g,mem_inertiaGroupAt_iff.mpr h,e⟩

end Line

open Lean in
run_cmd do
  for name in [``Line.linear_uniformizer, ``Line.origin_small, ``Line.primitive_collision] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
