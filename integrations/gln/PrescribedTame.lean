/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:22:55 +08:00
-/
import integrations.gln.DiskModels
import integrations.gln.TameGeometry

/-! # The tame comparison with its prescribed twist powers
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
open External
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type*} {n p : ℕ} {w : Fin n → I} {k K : Type}
    [Field k] [Finite k] [Field K] [Algebra (AlgebraicClosure k) K] [IsAlgClosed K]
    [Fact p.Prime] [CharP k p]
    (M : Detectors.Frame (colorConstants w k) K) (Y : RootFrame (colorExtension w k))

local notation "𝕜" => AlgebraicClosure k

/-- The same map preserves all the geometric markings, realizes the
prime-power action and descends prime-to-p extensions on every cover. -/
theorem prescribed_tame {e : ℕ} (hn : (n:𝕜) ≠ 0) (hn₂ : 2 ≤ n)
    (large : n < p) (size : Nat.card k = p^e) (he : 0 < e) :
    let X := colorChart w k
    ∃ (s : completion (stabilizer w) →* X.tameGroup p) (φ : X.tameGroup p ≃ₜ* X.tameGroup p),
      let q := s.comp (incl (stabilizer w))
      let D := q '' twists (stabilizer w)
      Nonempty (X.TameAction p (frobeniusPower φ e)) ∧
      Continuous s ∧ Surjective s ∧ OnCovers p s ∧
      MarkedLevels (M.independent Y) hn (tameDeck M Y p) q ∧
      (∀ x ∈ D, IsConj (x ^ p) (φ x)) ∧ MarkedAction φ D ∧ D ⊆ X.tameMap p '' X.loops ⊤ := by
  have count : n ≤ Nat.card k := size.symm ▸ large.le.trans (Nat.le_self_pow he.ne' p)
  obtain ⟨s,c,sur,o,u⟩ := ComplexPoints.marked_tame_braid Y M hn (by omega) large count
  have r : MarkedLevels (M.independent Y) hn (tameDeck M Y p) (s.comp (incl (stabilizer w))) := u
  obtain ⟨T⟩ := prime_action (Coord w) k p
  obtain ⟨φ,v,t⟩ := OpenChart.tame_full T (divisor_ne_zero w k) (fixes_divisor w) size he
  have m := turn_model M Y hn large
  refine ⟨s,φ,t,c,sur,o,r,?_,m.marked T r hn₂ count large v⟩
  rintro _ ⟨b,h,rfl⟩
  exact (m.twist T r hn₂ count large v h).2

open Lean in
run_cmd do
  for name in [``prescribed_tame] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
