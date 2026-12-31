/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:04:04 +08:00
-/
import integrations.gln.ColoredMonodromy
import CatLib.FusionCategory.Frobenius.MonodromyBraids

/-! # Bounded braid monodromy of a tame configuration layer -/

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

include A p in
/-- A tame layer yields a quotient of the discrete colored braid group.
The order bound holds on all disk twists, including those reached by
paths which permute the colors. -/
theorem braid_monodromy (t : (m:K) ≠ 0) (pos : 0 < n) (large : n < p)
    (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (through : Through L π) (sur : Surjective π) (unram : Diagonal.Unramified h hn L π) :
    ∃ q : stabilizer w →* Q, Surjective q ∧ ∀ b ∈ twists (stabilizer w), q b ^ m = 1 := by
  obtain ⟨i,hc⟩ := Witt.complex p k
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap (W p k) _)).toAlgebra
  have : IsScalarTower (W p k) (FractionRing (W p k)) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Y,B⟩ := Diagonal.data p h hn A.pos t A.root
  have U := algebraized A B
  have P := configuration_cover (witt_parameters h hn) t U.cover
  obtain ⟨V,zero,T,D⟩ := bounded_reading A B U P st full through sur unram
  exact D.braid pos (good_origin (Fact.out : p.Prime) zero large)

open Lean in
run_cmd do
  for name in [``braid_monodromy] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
