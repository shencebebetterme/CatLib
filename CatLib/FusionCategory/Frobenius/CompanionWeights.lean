/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:09:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LowWeightSpaces
public import CatLib.FusionCategory.Frobenius.FrobeniusSums
public import CatLib.FusionCategory.Frobenius.CharacterCounting

/-! # Transporting rigidity by the trace formula

The geometric input here consists of rational point tests and the
weight expansion of the endomorphism trace sums at each coefficient
place. The argument deduces preservation of both the geometric
commutant and parabolic H¹. In particular, irreducibility and rigidity of
the companion are conclusions under geometric semisimplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module

variable {A G V : Type} [Group A] [Group G] [TopologicalSpace A]
    [AddCommGroup V] [Module ℂ V]

/-- The tests include the Frobenius classes and their inverses. We allow
repeated tests, as different rational points can give the same class. -/
structure PointTests (A : Type) [Group A] [TopologicalSpace A] where
  tests : Set A
  dense : Dense tests
  pts : ℕ → Multiset A
  mem : ∀ m, 0 < m → ∀ a ∈ pts m, a ∈ tests ∧ a⁻¹ ∈ tests
  high : ℝ
  middle : ℝ
  pos : 0 < middle
  gap : middle < high

namespace PointTests
variable (X : PointTests A) (s : G →* A) (S : Set G)

/-- Trace of the action on endomorphisms, summed over the points. -/
def endSum (ρ : Representation ℂ A V) (m : ℕ) : ℂ :=
  ((X.pts m).map (fun a => character ρ a * character ρ a⁻¹)).sum

/-- The weight and comparison input for one coefficient place. The
multiplicities in the two top circles refer to actual Betti spaces. -/
def TraceFormula (ρ : Representation ℂ A V) : Prop :=
  ∃ P : WeightExpansion X.high X.middle (degreeZero (pull ρ s)) (degreeOne S (pull ρ s)),
    ∀ m : ℕ, 0 < m → P.moment m = X.endSum ρ m

variable {X s S} {ρ τ : Representation ℂ A V}

theorem endSum_eq (h : ∀ a ∈ X.tests, character ρ a = character τ a) (m : ℕ) (hm : 0 < m) :
    X.endSum ρ m = X.endSum τ m := by
  unfold endSum
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨hu,hv⟩ := X.mem m hm a ha
  rw [h a hu,h _ hv]

theorem dimensions (p : X.TraceFormula s S ρ) (q : X.TraceFormula s S τ)
    (h : ∀ a ∈ X.tests, character ρ a = character τ a) :
    degreeZero (pull ρ s) = degreeZero (pull τ s) ∧
    degreeOne S (pull ρ s) = degreeOne S (pull τ s) := by
  obtain ⟨P,hP⟩ := p
  obtain ⟨Q,hQ⟩ := q
  exact P.dimensions Q X.pos X.gap fun m hm =>
    (hP m hm).trans ((endSum_eq h m hm).trans (hQ m hm).symm)

theorem transport [Group.FG G] [FiniteDimensional ℂ V]
    (p : X.TraceFormula s S ρ) (q : X.TraceFormula s S τ)
    (h : ∀ a ∈ X.tests, character ρ a = character τ a)
    (irr : (pull ρ s).IsIrreducible)
    (rig : Parabolic S (Rep.of ((pull ρ s).linHom (pull ρ s))))
    (ss : (pull τ s).IsSemisimpleRepresentation) :
    (pull τ s).IsIrreducible ∧ Parabolic S (Rep.of ((pull τ s).linHom (pull τ s))) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (pull ρ s).asModule
  obtain ⟨u,v⟩ := dimensions p q h
  exact ⟨irreducible_of_degreeZero ss (u.symm.trans (degreeZero_one irr)),
    (degreeOne_zero S).mp (v.symm.trans ((degreeOne_zero S).mpr rig))⟩

end PointTests
end CatLib.Frobenius.External.Companion
