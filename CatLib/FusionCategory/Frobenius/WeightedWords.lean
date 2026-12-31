/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:28:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicFrobeniusOperator
public import CatLib.FusionCategory.Frobenius.SpecializationMap

/-! # Profinite words with a pentagon identity and two weight tests -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


abbrev FreePair := completion (FreeGroup (Fin 2))
def first : FreePair := incl _ (FreeGroup.of 0)
def second : FreePair := incl _ (FreeGroup.of 1)

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {ℓ p M : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

def pairHom (x y : G) : FreeGroup (Fin 2) →* G := FreeGroup.lift ![x,y]

@[simp] theorem pairHom_first (x y : G) : pairHom x y (FreeGroup.of 0) = x := by
  simp [pairHom]

@[simp] theorem pairHom_second (x y : G) : pairHom x y (FreeGroup.of 1) = y := by
  simp [pairHom]

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

def evaluate (x y : G) : FreePair →ₜ* G := (extend_compact (pairHom x y)).choose

theorem evaluate_incl (x y : G) (g : FreeGroup (Fin 2)) :
    evaluate x y (incl _ g) = pairHom x y g := (extend_compact (pairHom x y)).choose_spec g

@[simp] theorem evaluate_first (x y : G) : evaluate x y first = x :=
  (evaluate_incl x y _).trans (pairHom_first _ _)

@[simp] theorem evaluate_second (x y : G) : evaluate x y second = y :=
  (evaluate_incl x y _).trans (pairHom_second _ _)

end

/-- The five evaluations use only the two-strand twists and the
double crossings of a two-strand cable with a single strand. -/
structure PentagonWord (f : FreePair) : Prop where
  left : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (x : G), evaluate x 1 f = 1
  right : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (x : G), evaluate 1 x f = 1
  five : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] (a b c : G),
    a*b*a = b*a*b → b*c*b = c*b*c → a*c = c*a →
    evaluate (a^2) (b*c^2*b) f * evaluate (b*a^2*b) (c^2) f =
      evaluate (b^2) (c^2) f * evaluate (a*b^2*a) (c*b^2*c) f * evaluate (a^2) (b^2) f

def LowerBound [FiniteDimensional ℂ V] (L : End ℂ V) : Prop :=
  ∀ z ∈ L.charpoly.roots, 1 ≤ ‖z‖

def UpperBound [FiniteDimensional ℂ V] (L : End ℂ V) : Prop :=
  ∀ z ∈ L.charpoly.roots, ‖z‖ ≤ 1

/-- Test an arbitrary continuous cyclic system whose local orders divide M.
Both lifts are tested on the same arithmetic system. -/
def WeightedWord (κ : ℂ ≃+* PadicAlgCl ℓ) (p M : ℕ) (f : FreePair) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ FreePair V) (v : V) (u : (End ℂ V)ˣ),
    PlaceContinuous κ.toRingHom ρ → Avoids κ p ρ →
    Spanning ρ v → u.val v = v → ρ first ^ M = 1 → ρ second ^ M = 1 →
    u.val * ρ first = ρ first * u.val →
    u.val * ρ second = ρ (f⁻¹ * second * f) * u.val →
    LowerBound u.val ∧ LowerBound (ρ f * u.val) ∧
      (UpperBound u.val → ρ.IsSemisimpleRepresentation)

def WeightedPentagons : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ), p.Prime → ℓ ≠ p →
    ∀ (M : ℕ), 0 < M → ∀ U : Set FreePair, IsOpen U → 1 ∈ U →
      ∃ f ∈ U, PentagonWord f ∧ WeightedWord κ p M f

end CatLib.Frobenius.Growth
