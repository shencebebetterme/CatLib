/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.GroupTheory.AbelianThreeCocycle
public import CatLib.GroupTheory.Cocycle3

@[expose] public section
/-! # Identities for abelian 3-cocycles -/

namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The first projection forgets the braiding while retaining the pentagon. -/
def associator (ζ : cocycles G A) : associatorCocycles G A :=
  ⟨ζ.val.1, (show Laws ζ.val.1 ζ.val.2 from ζ.property).pentagon⟩

variable {ω : G → G → G → A} {c : G → G → A}

theorem Laws.mul {η : G → G → G → A} {d : G → G → A}
    (h : Laws ω c) (h' : Laws η d) : Laws (ω * η) (c * d) :=
  (cocycles G A).mul_mem (x := (ω, c)) (y := (η, d)) h h'

theorem Laws.inv (h : Laws ω c) : Laws ω⁻¹ c⁻¹ :=
  (cocycles G A).inv_mem (x := (ω, c)) h

/-- Monodromy is multiplicative in the second degree as well. -/
theorem monodromy_mul_right (h : Laws ω c) (a b d : G) :
    c a (b * d) * c (b * d) a = (c a b * c b a) * (c a d * c d a) := by
  rw [mul_comm (c a (b * d)), monodromy_mul h, mul_comm (c b a), mul_comm (c d a)]

theorem monodromy_one_left (h : Laws ω c) (a : G) : c 1 a * c a 1 = 1 := by
  simpa using (monodromy_mul h 1 1 a).symm

theorem monodromy_one_right (h : Laws ω c) (a : G) : c a 1 * c 1 a = 1 := by
  rw [mul_comm, monodromy_one_left h]

/-- With trivial `ω`, the pair `(1, c)` is an abelian 3-cocycle exactly when `c` is a
bicharacter. -/
theorem laws_one_iff_bicharacter (c : G → G → A) :
    Laws (1 : G → G → G → A) c ↔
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

end CatLib.AbelianThreeCocycle
