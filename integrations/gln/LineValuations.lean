/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:34:26 +08:00
-/
import integrations.gln.PrescribedTame
import integrations.gln.RationalValuation
import CatLib.FusionCategory.Frobenius.TestLines.PoleShape

/-! # Residues and pole orders for the clean test curves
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
open External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Sphere RootFrame
open Polynomial IsLocalRing RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree
open SpecializationValuationComparison
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p : ℕ} {w : Fin n → I} {k K : Type}
    [Field k] [Finite k] [Field K] [Algebra (AlgebraicClosure k) K] [IsAlgClosed K]
    [Fact p.Prime] [CharP k p] {W : ValuationSubring (Cl (RatFunc k))}
    {M : Detectors.Frame (colorConstants w k) K} {Y : RootFrame (colorExtension w k)}

local notation "𝕜" => AlgebraicClosure k

include p in
theorem geometric_residue {v : Line.Place k} (hw : below W = v.val)
    (j : 𝕜 →+* ResidueField W) : Surjective j := by
  have card := card_at (t := p) (ratFunc_isFunField k) hw
  have : Finite (ResidueField (below W)) :=
    Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ Nat.card_pos.ne')
  let := Fintype.ofFinite (ResidueField (below W))
  let := j.toAlgebra
  apply Relative.residue_surjective
  intro a ha
  let r := ResidueField.map (FamCut.BelowInclusion W)
  let x : ResidueField (below W) := residue _ ⟨a,ha⟩
  change r x ∈ j.range
  by_cases z : x = 0
  · rw [z,map_zero]
    exact j.range.zero_mem
  have u : 0 < Fintype.card (ResidueField (below W)) - 1 :=
    Nat.sub_pos_of_lt Fintype.one_lt_card
  exact scalar_of_pow_one (k := 𝕜) u (by rw [← map_pow,FiniteField.pow_card_sub_one_eq_one _ z,map_one])

omit [Finite k] [Fact p.Prime] [CharP k p] in
theorem degree_drop (e : below W = (pl none).val)
    (g P : k[X]) (lt : g.natDegree < P.natDegree) :
    W.valuation (Line.poly k g / Line.poly k P) < 1 := by
  have nz := ne_zero_of_natDegree_gt (lt_of_le_of_lt (Nat.zero_le _) lt)
  by_cases m : g = 0
  · simp [m]
  rw [Line.poly,RingHom.comp_apply,RingHom.comp_apply,← map_div₀,
    ← FunctionFieldLFunctionRoots₂.valuation_comap_algebraMap_lt_one_iff₂]
  change (below W).valuation _ < 1
  rw [e,(pl_valuation_isEquiv_wv none).lt_one_iff_lt_one,map_div₀,
    wv_none_polynomial_eq_exp_natDegree m,wv_none_polynomial_eq_exp_natDegree nz,
    div_lt_one₀ WithZero.exp_pos,WithZero.exp_lt_exp]
  exact_mod_cast lt

omit [Fact p.Prime] [CharP k p] in
theorem constant_regular (W : ValuationSubring (Cl (RatFunc k))) (a : k) :
    Line.poly k (C a) ∈ W := by
  rw [Line.poly,RingHom.comp_apply,RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C]
  change (algebraMap k (RatFunc k)) a ∈ below W
  rw [← (below W).valuation_le_one_iff]
  by_cases m : a = 0
  · simp [m]
  exact (FiniteField.valuation_algebraMap_eq_one _ a m).le

open Lean in
run_cmd do
  for name in [``geometric_residue, ``degree_drop, ``constant_regular] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
