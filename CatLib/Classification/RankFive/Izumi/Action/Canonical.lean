/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:47:27 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.MatrixReversal
public import CatLib.FusionCategory.FusionMultiplicity.RelabelVertices
public import CatLib.FusionCategory.FusionMultiplicity.GaugeTransport

/-! # The canonical reflection of each Galois form

The action uses the same relabelings as the initial model. All scalar
changes affect only the recoupling coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib

namespace FusionMultiplicity.Rules.Symmetry
variable {I M k l G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] [Field l] [Group G] {N : Rules I M} {P : N.Recoupling k}

/-- A relabeling action survives a change of the coefficient field. -/
def map (s : Symmetry P G) (f : k →+* l) : Symmetry (P.map f) G where
  relabel := s.relabel
  preserves g a b c d p q := congrArg f (s.preserves g a b c d p q)
  one := s.one
  mul := s.mul

end FusionMultiplicity.Rules.Symmetry

namespace IzumiXu.Action
open CategoryTheory Matrix FusionMultiplicity FusionMultiplicity.Rules
open Galois CyclicTwo CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (σ : ℂ ≃+* ℂ)

scoped instance action : CategoricalGroupAction Two (Space .six σ) :=
  (Reflection.symmetry.map σ.toRingHom).action

scoped instance tensorAction : TensorGroupAction ℂ Two (Space .six σ) :=
  (Reflection.symmetry.map σ.toRingHom).tensorAction

/-- The equivariantization by the standard reflection of a Galois form. -/
abbrev Fixed := EquivariantObject Two (Space .six σ)

def marks (A : Matrix (Fin 6) (Fin 6) ℂ) (a b c : Label) : Matrix (Fin 6) (Fin 6) ℂ :=
  if a = 3 ∧ b = 3 ∧ c = 3 then A else 1

variable (A B : Matrix (Fin 6) (Fin 6) ℂ) (a b c : Label)

@[simp] theorem marks_heavy : marks A 3 3 3 = A := by simp [marks]

@[simp] theorem marks_dual : marks A (dual a) (dual b) (dual c) = marks A a b c := by
  have d : ∀ x, dual x = 3 ↔ x = 3 := by decide
  simp [marks,d]

theorem marks_mul : marks A a b c * marks B a b c = marks (A * B) a b c := by
  unfold marks
  split <;> simp

theorem SingleBlock.marks_eq {A} {u : Gauge} (s : SingleBlock u A) :
    vertex u a b c = marks A a b c := by
  by_cases h : a = 3 ∧ b = 3 ∧ c = 3
  · rcases h with ⟨rfl,rfl,rfl⟩
    exact s.exceptional.trans (marks_heavy A).symm
  · rw [marks,ite_eq_right h,s.trivial a b c h]

theorem carries_flip :
    (coefficients .six σ).Carries (act (Space .six σ) flip) dual (marks reversal) := by
  let S := Reflection.symmetry.map σ.toRingHom
  have p := (S.relabel flip).carries (S.preserves flip)
  refine p.congr rfl ?_
  intro a b c
  change (Matrix.of fun i j => if Reflection.slot (dual a) (dual b) (dual c) i = j then 1 else 0) =
    marks reversal a b c
  have d : ∀ x, dual x = 3 ↔ x = 3 := by decide
  ext i j
  by_cases h : a = 3 ∧ b = 3 ∧ c = 3
  · rcases h with ⟨rfl,rfl,rfl⟩
    rw [marks_heavy]
    rfl
  · simp [Reflection.slot,Reflection.index,d,h,marks,Matrix.one_apply]

end IzumiXu.Action
end CatLib
