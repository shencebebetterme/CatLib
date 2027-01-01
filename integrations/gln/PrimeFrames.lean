/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:06:02 +08:00
-/
import integrations.gln.AuxiliaryCharacters

/-! # Prime-degree frames on the punctured rational line
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open External External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line

variable {p : ℕ} [Finite k] {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V]
    {ρ : Representation (SeriesClosure ℓ) (Rational.geometric k) V}

open Rational
local notation "Fr" => External.Companion.frobenius
variable {m : ℕ}
variable (A : ThreePointSystem ℓ p k V ρ) {g h : geometric k} {i j : ℕ}

open Cv
variable {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    {F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ)}
    {w : Sat k (RatFunc k) (PadicAlgCl ℓ)} {r : ℕ}
open Cv ConverseTheoremTwists TwoCharacters Supercuspidality UnramifiedCorrespondenceAssembly

/-- The conductor depth can be increased with the auxiliary prime,
the uniformizers, the residue character and the base field fixed. -/
structure FrameFamily (k : Type) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) where
  chart : CoordinateChart (RatFunc k)
  ok : IsAdmissibleCurveCoordinates chart k (Tripod.cuts k)
  distinct : ℓ ≠ chart.p
  embed : HR.Qb →+* PadicAlgCl ℓ
  sq : PadicAlgCl ℓ
  square : sq ^ 2 = ↑(chart.p ^ chart.f)
  v : P k (RatFunc k)
  outside : v.val ∉ Tripod.cuts k
  prime : v.deg.Prime
  large : r+1 < v.deg
  pi : P k (RatFunc k) → (RatFunc k)ˣ
  residueChar : Lo.κ v.1 → PadicAlgCl ℓ
  bound : Sys chart ℓ (Tripod.cuts k) → ℕ
  frame : ℕ → AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ)
  character : ℕ → Sys chart ℓ (Tripod.cuts k)
  admissible : ∀ n, IsFrameWithGaloisCharacter bound (frame n) (character n)
  cuts : ∀ n V, V ∈ (frame n).S ↔ V.1 ∈ Tripod.cuts k
  fixed : ∀ n, (frame n).v = v
  root : ∀ n, (frame n).sq = sq
  depth : ∀ n, n ≤ (frame n).m
  uniformizers : ∀ n, (frame n).pi = pi
  residue_char : ∀ n, residueAdditiveCharacter (frame n) v = residueChar

theorem frameFamily (k : Type) [Field k] [Finite k] [CharP k p]
    (ne : ℓ ≠ p) (r : ℕ) : Nonempty (FrameFamily k ℓ r) := by
  let S := Tripod.cuts k
  obtain ⟨C,ok⟩ := hCh_holds k (RatFunc k) S RatFuncLinearPrimes.isFunField
    Tripod.cuts_finite Tripod.cut_exists
  have : Fact C.p.Prime := ⟨ok.1⟩
  have d : ℓ ≠ C.p := ne.trans_eq (CharP.eq k ‹CharP k p› (DegreeCharacterDensity.chr ok).1)
  let j : HR.Qb →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨sq,e⟩ := IsAlgClosed.exists_pow_nat_eq (↑(C.p ^ C.f) : PadicAlgCl ℓ)
    (show 0 < 2 by decide)
  have av := ks_holds₂.2.1 ℓ k (RatFunc k) C S j sq ok d e
  obtain ⟨v,hv,pr,large⟩ := MatchingTwistExistence.plp ok d av xMin_holds (r+1)
  obtain ⟨b,pi,κ,h⟩ := frame_family j ok d e hv
  choose F χ a t y s m u z using h
  exact ⟨⟨C,ok,d,j,sq,e,v,hv,pr,large,pi,κ,b,F,χ,a,t,y,s,m,u,z⟩⟩

omit [Finite k] in
theorem FrameFamily.coprime (B : FrameFamily k ℓ r) (n : ℕ) :
    Nat.Coprime (B.frame n).v.deg (r+1) := by
  rw [B.fixed]
  exact Nat.coprime_of_lt_prime (by omega) B.large B.prime

end Modular

open Lean in
run_cmd do
  for name in [``Modular.frameFamily, ``Modular.FrameFamily.coprime] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
