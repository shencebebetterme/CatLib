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

namespace IsAbelianMulCocycle₃

variable {ω : G → G → G → A} {c : G → G → A}

/-- Abelian 3-cocycles pull back along group homomorphisms. -/
theorem comp {H : Type*} [CommGroup H] (h : IsAbelianMulCocycle₃ ω c) (f : H →* G) :
    IsAbelianMulCocycle₃ (fun x y z => ω (f x) (f y) (f z)) (fun x y => c (f x) (f y)) := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩
  · simpa only [map_mul] using h.1 (f g₁) (f g₂) (f g₃) (f g₄)
  · simpa only [map_mul] using h.2.1 (f g₁) (f g₂) (f g₃)
  · simpa only [map_mul] using h.2.2 (f g₁) (f g₂) (f g₃)

end IsAbelianMulCocycle₃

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
