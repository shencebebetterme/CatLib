/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:37:14 +08:00
-/
import integrations.gln.BraidMonodromy
import integrations.gln.IntegralPoints
import CatLib.FusionCategory.Frobenius.WittRefinement

/-! # Extending the braid image over any finite configuration layer -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open Arrangement Diagonal
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {x : Fin n → K}
open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
variable {H : Subgroup (Equiv.Perm (Fin n))} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}
    {L : IntermediateField k K} {y : Form n → Kˣ} {Y : Form n → (W p K)ˣ}
    {f : ∀ i, Flag k (values (units h hn)) i n}
variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]
    [Algebra (fieldOf k (units h hn)) L] [IsScalarTower (fieldOf k (units h hn)) L K]
    [FiniteDimensional (fieldOf k (units h hn)) L] [IsGalois (fieldOf k (units h hn)) L]
    [IsAlgClosed K] [IsAlgClosed k] [Countable k]
    (A : Layer m (units h hn) y L f) (B : LiftData k m (units h hn) y (forms p h hn) Y)

open ColoredBraid Sphere
variable {ι : Type*} {Q : Type} [Group Q] {w : Fin n → ι} {π : Diagonal.group k x (colorPerm w) →* Q}


open External.Companion.ColoredCoordinates
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
variable {l : Type} [Field l] [Finite l] [CharP l p]
    (e : k ≃+* AlgebraicClosure l) (R : RootFrame (colorExtension w l))

theorem cover_functions (n : ℕ) (pos : 0 < n) : CoverFunctions n :=
  fun {_ _} _ _ _ _ _ {_} h => model pos h

include A p e in
/-- A layer yields a braid quotient whose relative prime-to-p extensions
are all realized on the geometric configuration group. -/
theorem refinement_monodromy (t : (m:K) ≠ 0) (pos : 0 < n) (large : n < p)
    (cop : ¬ p ∣ m) (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (through : Through L π) (sur : Surjective π) (unram : Diagonal.Unramified h hn L π) :
    ∃ q : stabilizer w →* Q, Surjective q ∧ (∀ b ∈ twists (stabilizer w), q b ^ m = 1) ∧
      Images.Extends p (colorGroup R m) (twists (stabilizer w)) m q := by
  obtain ⟨i,hc⟩ := Witt.complex p k
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap (W p k) _)).toAlgebra
  have : IsScalarTower (W p k) (FractionRing (W p k)) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Y,B⟩ := Diagonal.data p h hn A.pos t A.root
  have U := algebraized A B
  have P := configuration_cover (witt_parameters h hn) t U.cover
  exact extends_record A B U P e R st full pos large cop through sur unram (cover_functions n pos)

open Lean in
run_cmd do
  for name in [``cover_functions, ``refinement_monodromy] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
