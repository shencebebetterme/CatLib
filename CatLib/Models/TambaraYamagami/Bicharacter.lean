/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Symmetric non-degenerate bicharacters on finite abelian groups: existence over an algebraically
closed field of characteristic zero, the identification of the group with its character group,
and the two square roots of the inverse of the order.
-/
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
namespace TambaraYamagami

section Parameters

variable {A : Type*} [CommGroup A] {k : Type*} [Field k]

/-- A bicharacter `χ` is injective as a map from the group to its characters exactly when only
the unit element pairs trivially with every element. -/
theorem injective_iff_forall_eq_one (χ : A →* A →* kˣ) :
    Function.Injective χ ↔ ∀ a, (∀ b, χ a b = 1) → a = 1 := by
  rw [injective_iff_map_eq_one]
  exact forall_congr' fun a =>
    ⟨fun h hb => h (MonoidHom.ext hb), fun h ha => h fun b => by rw [ha]; rfl⟩

variable [Finite A] [IsAlgClosed k] [CharZero k]

end Parameters

section Form

variable {k : Type*} [Field k]

/-- The bicharacter `(a, b) ↦ ψ (β a b)` of the multiplicative copy of an additive group `V`, for
a biadditive form `β` on `V` with values in `W` and an additive character `ψ` of `W`. -/
def formBicharacter {V W : Type*} [AddCommGroup V] [AddCommGroup W] (β : V → V → W)
    (hl : ∀ x x' y, β (x + x') y = β x y + β x' y) (hr : ∀ x y y', β x (y + y') = β x y + β x y')
    (ψ : AddChar W kˣ) : Multiplicative V →* Multiplicative V →* kˣ :=
  MonoidHom.mk'
    (fun a => MonoidHom.mk' (fun b => ψ (β a.toAdd b.toAdd))
      (fun b c => by rw [toAdd_mul, hr, AddChar.map_add_eq_mul]))
    (fun a a' => MonoidHom.ext fun b => by
      change ψ (β (a * a').toAdd b.toAdd) = ψ (β a.toAdd b.toAdd) * ψ (β a'.toAdd b.toAdd)
      rw [toAdd_mul, hl, AddChar.map_add_eq_mul])

/-- The additive character of the integers modulo two with the value `-1` at `1`. -/
def signChar (k : Type*) [Field k] : AddChar (ZMod 2) kˣ :=
  AddChar.zmodChar 2 (ζ := (-1 : kˣ)) (by simp)

/-- The character `signChar` takes the value `-1` at `1`. -/
theorem signChar_one : signChar k 1 = -1 := by
  rw [signChar, AddChar.zmodChar_apply]
  simp [ZMod.val_one]

/-- Where `2 ≠ 0`, the character `signChar` is trivial only at `0`. -/
theorem signChar_eq_one_iff (h2 : (2 : k) ≠ 0) (x : ZMod 2) : signChar k x = 1 ↔ x = 0 := by
  have hne : (-1 : kˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : k) = 1 := by simpa using congrArg Units.val h
    exact h2 (by linear_combination -h1)
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · simp
  · rw [signChar_one]
    exact ⟨fun h => absurd h hne, fun h => absurd h (by decide)⟩

end Form

end TambaraYamagami
