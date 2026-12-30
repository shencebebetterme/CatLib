/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Canonical
public import CatLib.FusionCategory.FusionMultiplicity.GaugeFunctor

/-! # Marked tensor autoequivalences of the multiplicity-six models -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu
open CategoryTheory Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The rigid form associated to the conjugate coefficients. -/
def Galois.rigidForm (s : Branch) (σ : ℂ ≃+* ℂ) : (rules s).RigidForm ℂ where
  data := Galois.coefficients s σ
  dual := dual
  invol := involutive
  uniqueVac := vacuum_unique s
  invertible a := isUnit_iff_ne_zero.mpr (Galois.vacuum_ne s σ a)
  snake := Galois.vacuum_eq s σ

namespace Action
open Galois Harmonic

variable (σ : ℂ ≃+* ℂ)

/-- A tensor equivalence fixing the simple objects acts after marking
by a single harmonic symmetry, repeated on three character spaces. -/
theorem marked (F : Space .six σ ⥤ Space .six σ)
    [F.Monoidal] [F.Linear ℂ] [F.Full] [F.Faithful] [F.Additive]
    (lines : ∀ a, Nonempty (F.obj (line .six σ a) ≅ line .six σ a)) :
    ∃ U : Mat, Harmonic.Symmetry U ∧ (coefficients .six σ).Carries F id (marks (block (U.map σ))) := by
  obtain ⟨u,p,h⟩ := (rigidForm .six σ).carries_gauge F lines
  obtain ⟨s,U,t,g⟩ := transport_to_symmetry σ p
  exact ⟨U,t,(h.rescale s).congr rfl (fun a b c => g.marks_eq a b c)⟩

/-- Every harmonic symmetry is realized by an actual tensor autoequivalence. -/
theorem realize {U : Mat} (h : Harmonic.Symmetry U) :
    ∃ (E : Space .six σ ≌ Space .six σ)
      (_ : E.functor.Monoidal) (_ : E.functor.Linear ℂ),
      (coefficients .six σ).Carries E.functor id (marks (block (U.map σ))) := by
  obtain ⟨u,p,g⟩ := transport_from_symmetry σ h
  obtain ⟨E,m,l,c⟩ := (coefficients .six σ).carries_of_fixed u p
  exact ⟨E,m,l,c.congr rfl (fun a b c => g.marks_eq a b c)⟩

end Action
end CatLib.IzumiXu
