/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:43:24 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols

/-! # Recoupling from integral channel data

Extend the numerator tables by zero on unsupported paths. The triangle
can then be checked on the same integer coordinates as the two inverse
equations and the pentagon.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.IntegerSymbols

variable {r slots : ℕ} [NeZero slots] {R : Type} [Zero R] (A : IntegerSymbols r R)
    (D : VariableSlots (Fin r) slots)
local notation "Label" => Fin r
local notation "ChannelPath" => Path Label (Fin slots)

/-- Agreement with the identity matrix for triples with middle input the unit. -/
abbrev Triangle : Prop :=
  ∀ (a b d : Label) (i : Fin slots), D.rules.allows a b d i →
    ∀ q : ChannelPath, D.supported A.numerator a D.unit b d (a, 0, i) q =
      if q = (b, 0, i) then A.scale else 0

namespace Evaluation
variable [Add R] {K : Type} [Field K] {value : R → K} {den : K}
    {A} (E : A.Evaluation value den)

include E

theorem forward (a b c d : Label) (p q : ChannelPath) :
    D.supported (A.F value den) a b c d p q =
      value (D.supported A.numerator a b c d p q) / den := by
  unfold VariableSlots.supported F
  split <;> simp [E.zero]

theorem inverse (a b c d : Label) (p q : ChannelPath) :
    D.supported (A.G value den) a b c d p q =
      value (D.supported A.inverseNumerator a b c d p q) / den := by
  unfold VariableSlots.supported G
  split <;> simp [E.zero]

theorem triangle (ht : A.Triangle D) (a b d : Label) (i : Fin slots)
    (hi : D.rules.allows a b d i) (q : ChannelPath) :
    D.supported (A.F value den) a D.unit b d (a, 0, i) q =
      if q = (b, 0, i) then 1 else 0 := by
  rw [E.forward D, ht a b d i hi]
  split <;> simp [E.scale, E.zero, E.ne]

/-- Evaluate a verified pair of numerator tables on a common slot set. -/
noncomputable def recoupling (hm : D.multiplicity = A.multiplicity)
    (rows : A.Rows) (columns : A.Columns) (pentagon : A.Pentagon) (triangle : A.Triangle D) :
    D.rules.Recoupling K :=
  D.recoupling (A.F value den) (A.G value den)
    (by rw [hm]; exact E.left_inverse rows)
    (by rw [hm]; exact E.right_inverse columns)
    (by rw [hm]; exact E.pentagon pentagon)
    (E.triangle D triangle)

end Evaluation
end CatLib.FusionMultiplicity.IntegerSymbols
