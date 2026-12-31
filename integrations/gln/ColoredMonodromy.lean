/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:38:40 +08:00
-/
import integrations.gln.DiagonalAtlas
import CatLib.FusionCategory.Frobenius.DiagonalQuotient

/-! # Surjectivity onto finite colored quotients -/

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
variable {Q : Type} [Group Q] {π : Diagonal.group k x H →* Q}

include A p in
theorem colored_monodromy (t : (m:K) ≠ 0) (st : Invariant x H L)
    (full : Full k x H) (through : Through L π) (sur : Surjective π)
    (b : Colored H) : ∃ s : (FundamentalGroup (Colored H) b)ᵐᵒᵖ →* Q, Surjective s := by
  obtain ⟨i,hc⟩ := Witt.complex p k
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap (W p k) _)).toAlgebra
  have : IsScalarTower (W p k) (FractionRing (W p k)) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Y,B⟩ := Diagonal.data p h hn A.pos t A.root
  have U := algebraized A B
  have P := configuration_cover (witt_parameters h hn) t U.cover
  obtain ⟨q,φ,act,s,_,u⟩ := marked_monodromy A B U st full through sur P b
  exact ⟨q.comp act,s.comp u.1⟩

open Lean in
run_cmd do
  for name in [``colored_monodromy] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
