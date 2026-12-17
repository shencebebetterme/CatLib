/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:44:13 +08:00
-/
module

public import CatLib.Models.SlTwo.Crossing

/-! # Generation by the fundamental weight

At every positive level, the vacuum occurs in `V₁ ⊗ V₁` and `V_{a+1}`
occurs in `V_a ⊗ V₁` whenever `a + 1 ≤ k`.
-/

@[expose] public section
namespace CatLib.SlTwo

/-- To reach every weight from `1`, it suffices to take summands after
tensoring on the right with the fundamental object `V₁`. -/
theorem induction_of_fusion_one_right {k : ℕ} (hk : 1 ≤ k) {P : Weight k → Prop}
    (initial : P ⟨1, by omega⟩)
    (step : ∀ a c, (channels k).allows a ⟨1, by omega⟩ c → P a → P c)
    (c : Weight k) : P c := by
  rcases c with ⟨n, hn⟩
  induction n with
  | zero => exact step _ _ ((allows_vacuum k _ _).mpr rfl) initial
  | succ n ih =>
    apply step ⟨n, by omega⟩ _ _ (ih (by omega))
    rw [allows_iff, fusion_one_right hk]
    simp

/-- A property of simple weights that is closed under fusion and holds at
the fundamental weight holds on the entire positive-level alcove. -/
theorem induction_of_fusion_one {k : ℕ} (hk : 1 ≤ k) {P : Weight k → Prop}
    (initial : P ⟨1, by omega⟩)
    (step : ∀ a b c, (channels k).allows a b c → P a → P b → P c)
    (c : Weight k) : P c :=
  induction_of_fusion_one_right hk initial (fun a b h ha ↦ step a _ b h ha initial) c

end CatLib.SlTwo
