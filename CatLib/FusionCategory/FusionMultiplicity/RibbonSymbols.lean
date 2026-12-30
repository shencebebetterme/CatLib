/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:23:08 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingSymbols
public import CatLib.FusionCategory.FusionMultiplicity.Specialization

/-! # Polynomial channel conditions for twists and dimensions

The row index records the incoming vertex. Both conditions are written
without divisions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

/-- Balancing on every multiplicity space, including the empty ones. -/
def BraidingSymbols.HasMonodromy {A : N.Recoupling k} (B : BraidingSymbols A)
    (θ : I → kˣ) : Prop :=
  ∀ a b c, ((θ a : k) * (θ b : k)) • (B.R a b c * B.R b a c) =
    (θ c : k) • (1 : Matrix (N.Slot a b c) (N.Slot a b c) k)

variable (N) (dual : I → I) (inv : Function.Involutive dual)
    (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))

/-- The incoming vacuum slot in the product of a label with its right dual. -/
def cupSlot (a : I) : N.Slot a (dual a) N.unit :=
  ⟨N.unitSlot, by
    have h := vac (dual a) N.unitSlot
    rw [inv a] at h
    simpa using h⟩

/-- The outgoing vacuum slot after the crossing. -/
def capSlot (a : I) : N.Slot (dual a) a N.unit :=
  ⟨N.unitSlot, by simp [vac]⟩

omit [Fintype I] [Fintype M] in
theorem capSlot_eq (a : I) (j : N.Slot (dual a) a N.unit) :
    j = N.capSlot dual vac a :=
  Subtype.ext (by simpa [capSlot, vac] using j.property)

variable {N}
namespace RigidForm
variable (P : N.RigidForm k)

/-- Input slot for closing a crossing. -/
abbrev cupSlot := N.cupSlot P.dual P.invol P.uniqueVac

/-- Output slot for closing a crossing. -/
abbrev capSlot := N.capSlot P.dual P.uniqueVac

theorem capSlot_eq (a : I) (j : N.Slot (P.dual a) a N.unit) : j = P.capSlot a :=
  N.capSlot_eq P.dual P.uniqueVac a j

/-- Closing the vacuum crossing and inserting the twist gives the specified
dimension. The single associator coefficient normalizes the cup. -/
def HasDimensions (B : BraidingSymbols P.data) (θ : I → kˣ) (d : I → k) : Prop :=
  ∀ a, (θ a : k) * B.R a (P.dual a) N.unit (P.cupSlot a) (P.capSlot a) =
    d a * P.data.F a (P.dual a) a a N.vacuum N.vacuum

end RigidForm
end CatLib.FusionMultiplicity.Rules
