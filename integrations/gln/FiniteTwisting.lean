/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:30:14 +08:00
-/
import integrations.gln.JointDuality

/-! # A uniform top term for the finite Galois comparison

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), LFunctions/ProductFormula/Assembly.lean
and Part06.lean. The determinant-one condition removes the divisor
factor before any comparison between coefficient rings.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open FunctionFieldLFunctionRoots
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem rank_one_uniform : R1u := by
  have e := fundamentalIdentity_holds
  have d := fieldOfCoverExists_holds
  have rc := reciprocity_of_fieldOfCoverExists d
  have df := derivation_different_holds
  obtain ⟨nt, bd⟩ := conductorInCoversImplication_of_nt conductorInCovers_of_reciprocity e d rc df
  have hk := FunctionFieldLFunctionRoots₂.heckeReciprocalRootsReduction_holds
    FunctionFieldLFunctionRoots₂.heckeFunctionalEquation_holds
    FunctionFieldLFunctionRoots₂.gaussSumProductFormula_holds
  exact rankOneImplicationOfDerivations_holds derivations_oneDimensional_holds rc hk e
    inducedEulerProduct_holds d nt df bd artinSchreier_local_form characterSum_lemma_holds

theorem determinant_congruence : CoefficientRingFourthCondition := by
  have e := fundamentalIdentity_holds
  have f := inducedEulerProduct_holds
  have fg := freeProL_geometricGroup_of_frobeniusOnTower frobeniusOnTower_holds
  have cg := invariantCharacters_of_frobeniusOnTower frobeniusOnTower_holds
  have tm := cocycleTrace_of_invariantCharacters e compactMatrixGroup_lemma_holds cg
  exact determinantCongruence_implication_holds fg
    (groupRingDeterminant_implication_holds tm fg e f DworkTheory.groupRingSeriesDetEqOne_holds)
    uo_holds e f groupRingUnits_holds

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ℓ p : ℕ} [Fact ℓ.Prime]
    {S T : ValuationSubringSet K} {J : Set (GK K)}
    {c : GK K → PadicAlgClosureIntegers₅ ℓ} {D : ClosureValuationSubring K → ℤ}
    {a : CharacterExponentFunction ℓ K}

section
variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra (PadicAlgClosureIntegers₅ ℓ) R]
    {d u : ℕ} {σ : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R u}

theorem finite_twisting (h : IsFunctionFieldCharPrimeToEll ℓ p k K)
    (z : WildCharacterFrame p T S J c D) (ta : IsTamelyMultiplicativeExponent p T a)
    (f : TwistingFormulaBasicPairs p (PadicAlgClosure₃ ℓ) T S J c D a)
    (nil : IsNilpotent (ℓ : R)) (hs : IsOpenKernelRepresentation ⊤ (InertiaOff₂ T) σ)
    (hw : IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ J) W) (dt : ∀ g, (W g).det = 1) :
    TopComparison p (T ∪ S) (sc (ProductFormulaTraceTheory.up R c) σ) W := by
  obtain ⟨fst,snd,third⟩ := brauerInductionImplication_holds characterInduction_holds
    nilpotentMonomial_holds fundamentalIdentity_holds inducedEulerProduct_holds
  have ft := snd ℓ p k K h _ _ _ _ _ _ z ta
    (fst ℓ p k K h _ (SecondReduction.rg ℓ) _ _ _ _ _ _ z ta f)
  have fr := determinant_congruence ℓ p k K h R (.inl nil) _ _ _ _ _ _ nil z ta ft
  obtain ⟨b,v⟩ := third ℓ p k K h R (.inl nil) T a d σ ta hs
  obtain ⟨n,t,e,y⟩ := v S J c D z (fst ℓ p k K h R (.inl nil) _ _ _ _ _ _ z ta fr) u W hw
  have one (B : ClosureValuationSubring K → ℤ) : dv p ⊤ W B = 1 := by
    simp [dv,dt]
  rw [one,mul_one] at y
  exact ⟨n,t,e,y⟩
end

open Cv

/-- Choose the conductor bound before the set of lower ramified places,
both ranks, and the coefficient ring. The auxiliary wild subgroup is
the entire wild inertia over the three punctures. -/
theorem FrameFamily.uniform_twisting [Finite k] {r : ℕ} (B : FrameFamily k ℓ r) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ T : ValuationSubringSet (RatFunc k),
    T.Finite → Disjoint T (Tripod.cuts k) → (∃ V ∈ T, V ≠ ⊤) →
    ∃ c : GK (RatFunc k) → PadicAlgClosureIntegers₅ ℓ,
      (∀ g, (c g.1 : PadicAlgCl ℓ) = ((B.character m).ρ g).val.det) ∧
      IsOpenKernelRepresentation ⊤ (InertiaOff₂ (Tripod.cuts k)) (o1 c) ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra (PadicAlgClosureIntegers₅ ℓ) R],
      IsNilpotent (ℓ : R) → ∀ d u (σ : MatrixValuedFunction (GK (RatFunc k)) R d)
        (W : MatrixValuedFunction (GK (RatFunc k)) R u),
      IsOpenKernelRepresentation ⊤ (InertiaOff₂ T) σ →
      IsOpenKernelRepresentation ⊤
        (InertiaOff₂ (Tripod.cuts k) ∪ WildInertiaOver B.chart.p (Tripod.cuts k)) W →
      (∀ g, (W g).det = 1) →
      PolynomialComparison B.chart.p (T ∪ Tripod.cuts k)
        (sc (ProductFormulaTraceTheory.up R c) σ) W ∧
      JointEquation B.chart.p T (Tripod.cuts k)
        (sc (ProductFormulaTraceTheory.up R c) σ) W := by
  have : Fact B.chart.p.Prime := ⟨B.ok.1⟩
  have h := CongruenceComparison.bs B.ok B.distinct
  obtain ⟨b,t⟩ := rank_one_uniform ℓ k (RatFunc k) B.chart (Tripod.cuts k)
    B.embed B.sq B.ok B.distinct B.square
  let N : OpenNormalSubgroup (GK (RatFunc k)) := ⟨⟨⊤,isOpen_univ⟩,inferInstance⟩
  refine ⟨b N,fun m hm T ft dj nz => ?_⟩
  obtain ⟨a,ta,v⟩ := t T ft dj nz
  obtain ⟨c,D,eq,_,z,f⟩ := v N _ (hm.trans (B.depth m)) _ _ (B.admissible m).2.1
  refine ⟨c,eq,z.wi.2.2.1,fun R _ _ _ nil d u σ W hs hw dt => ?_⟩
  have w : IsOpenKernelRepresentation ⊤ (InertiaOff₂ (Tripod.cuts k) ∪
      (WildInertiaOver B.chart.p (Tripod.cuts k) ∩ (N : Set _))) W :=
    ⟨hw.1,hw.2.1,fun g hg e => hw.2.2 g hg (e.imp id And.left)⟩
  refine ⟨polynomial_twisting h z hs w (finite_twisting h z ta f nil hs w dt),
    joint_duality h z ?_ w⟩
  refine ⟨hs.1,hs.2.1,fun g hg j => hs.2.2 g hg ?_⟩
  rcases j with ⟨t,⟨nt,bt⟩,i⟩|e
  · exact ⟨t,⟨nt,fun b => bt (.inl b)⟩,i⟩
  obtain ⟨⟨t,nt,bt,i⟩,_⟩ := z.wi.1 e
  exact ⟨t,⟨nt,z.fin.2.2.1.notMem_of_mem_right bt⟩,i⟩

open Lean in
run_cmd do
  for name in [``rank_one_uniform, ``determinant_congruence, ``finite_twisting,
      ``FrameFamily.uniform_twisting] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
