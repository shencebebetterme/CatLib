/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:26:10 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingSymbols
public import CatLib.FusionCategory.FusionMultiplicity.Duality

/-! # Invertibility of the vacuum crossing

When the outgoing fusion space has only one allowed slot, an entry of
the braiding into this slot is a unit. Thus the dimension equation also
proves invertibility of the vacuum associator entry needed for rigidity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

namespace BraidingSymbols
variable {A : N.Recoupling k} (B : BraidingSymbols A)

/-- A row with a single possible target has an invertible entry. -/
theorem slot_isUnit {a b c : I} (i : N.Slot a b c) (j : N.Slot b a c)
    (u : ∀ l, l = j) : IsUnit (B.R a b c i j) := by
  have h := congrArg (fun D => D i i) (B.mul_inv a b c)
  change (B.R a b c * B.invR a b c) i i = (1 : Matrix _ _ k) i i at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at h
  · exact IsUnit.of_mul_eq_one _ h
  · exact fun l _ hne => (hne (u l)).elim
  · simp

/-- The vacuum dimension equation forces both of its factors to be units.
The dimension can be specified by an arbitrary scalar. -/
theorem vacuum_units {a b : I} (i : N.Slot a b N.unit) (j : N.Slot b a N.unit)
    (u : ∀ l, l = j)
    {θ : kˣ} {d : k}
    (h : (θ : k) * B.R a b N.unit i j = d * A.F a b a a N.vacuum N.vacuum) :
    IsUnit d ∧ IsUnit (A.F a b a a N.vacuum N.vacuum) := by
  have t := B.slot_isUnit i j u
  rw [← IsUnit.mul_iff, ← h]
  exact θ.isUnit.mul t

end BraidingSymbols
end CatLib.FusionMultiplicity.Rules
