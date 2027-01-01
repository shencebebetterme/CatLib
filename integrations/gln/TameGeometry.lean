/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:28:40 +08:00
-/
import integrations.gln.MarkedSystems
import integrations.gln.TameRefinement
import integrations.gln.ConfigurationIntegrality

/-! # Reducing quasi-unipotent integrality to the geometric markings
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Sphere Filter
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
variable {I : Type 1} {n e p r ℓ m : ℕ} {w : Fin n → I} {k : Type}
  [Field k] [Finite k] [Fact p.Prime] [CharP k p]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Frobenius-compatible markings and a supply of detecting curves.
The comparison on all covers is part of the same choice of map. -/
def TameGeometry (w : Fin n → I) (k : Type) [Field k] [Finite k] (p e : ℕ)
    [Fact p.Prime] [CharP k p] : Prop :=
  let X := colorChart w k
  let b := affine_point p (divisor_ne_zero w k)
  ∃ (s : completion (stabilizer w) →* X.tameGroup p) (φ : X.tameGroup p ≃ₜ* X.tameGroup p)
    (Y : X.TameAction p (frobeniusPower φ e)),
    let E := s.comp (incl (stabilizer w)) '' twists (stabilizer w)
    Continuous s ∧ Surjective s ∧ OnCovers p s ∧ MarkedAction φ E ∧
    E ⊆ X.tameMap p '' X.loops ⊤ ∧
    ∀ U : ArithmeticAction (frobeniusPower φ e), ∃ (W : ProfiniteGrp) (j : W →* X.tameGroup p),
      Continuous j ∧ j.range.FiniteIndex ∧ ParabolicCurves U.embed j
        (Y.j U '' ((X.unramified.classes p).tests b).forward) E p (Nat.card k) U.lift

theorem marked_input (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (w : Fin n → I) (r : ℕ)
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      TameGeometry w (GaloisField p (markedPeriod V (twists (stabilizer w)) r))
        p (markedPeriod V (twists (stabilizer w)) r)) :
    MarkedInput V (twists (stabilizer w)) r := by
  have := stabilizer_fg w
  intro ℓ m _ _ κ ι
  have many : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  refine (many.and_eventually (h.and ((eventually_gt_atTop ℓ).and (eventually_gt_atTop m)))).mono ?_
  rintro p ⟨pr,d,x,y⟩
  have fact : Fact p.Prime := ⟨pr⟩
  let k := GaloisField p (markedPeriod V (twists (stabilizer w)) r)
  obtain ⟨s,φ,Y,c,u,covers,act,marks,detect⟩ := @d fact
  have comp : Comparison p s := ⟨pr,c,u,covers.retains⟩
  refine ⟨(colorChart w k).tameGroup p,s,φ,comp,covers,act,fun U => ?_⟩
  obtain ⟨W,j,cj,fi,t⟩ := detect U
  have nz := divisor_ne_zero w k
  exact ⟨_,marked_system (colorChart w k) (affine_point p nz) Y U rfl nz x.ne y.ne
    comp.full_dense cj fi marks t⟩

theorem esnaultGroechenig_of_tame
    (h : ∀ {I : Type 1} {n : ℕ}, 3 ≤ n → ∀ (w : Fin n → I) (e : ℕ), 0 < e →
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], TameGeometry w (GaloisField p e) p e) :
    EsnaultGroechenig := by
  apply esnaultGroechenig_of_marked
  intro I n hn w V _ _ _ r _
  exact marked_input V w r (h hn w _ (Nat.factorial_pos _))

open Lean in
run_cmd do
  for name in [``marked_input, ``esnaultGroechenig_of_tame] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
