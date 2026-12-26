/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.GroupCohomology.AbelianCocycle

@[expose] public section
/-! # Identities for abelian 3-cocycles -/

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- With trivial `ω`, the pair `(1, c)` is an abelian 3-cocycle exactly when `c` is a
bicharacter. -/
theorem isAbelianMulCocycle₃_one_left_iff (c : G → G → A) :
    IsAbelianMulCocycle₃ (1 : G → G → G → A) c ↔
      (∀ a b d : G, c (a * b) d = c a d * c b d) ∧ ∀ a b d : G, c a (b * d) = c a b * c a d := by
  constructor
  · rintro ⟨-, h₁, h₂⟩
    refine ⟨fun a b d => ?_, fun a b d => ?_⟩
    · simpa using h₂ a b d
    · simpa [mul_comm] using h₁ a b d
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun _ _ _ _ => by simp, fun a b d => ?_, fun a b d => ?_⟩
    · simp [h₂, mul_comm]
    · simp [h₁]

end groupCohomology
