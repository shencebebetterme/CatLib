/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:24:01 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.SingleBlock
public import CatLib.Classification.RankFive.Izumi.Action.Faces

/-! # Exhaustion of the active recoupling faces -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Kronecker
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem shapes : ∀ a b c d x y : Label, 0 < rule .six a b x → 0 < rule .six x c d →
    0 < rule .six b c y → 0 < rule .six a y d →
    ((¬(a = 3 ∧ b = 3 ∧ x = 3)) ∧ (¬(x = 3 ∧ c = 3 ∧ d = 3)) ∧
      (¬(b = 3 ∧ c = 3 ∧ y = 3)) ∧ (¬(a = 3 ∧ y = 3 ∧ d = 3))) ∨
    (a ≠ 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 ∧ x = 3 ∧ y = 3) ∨
    (a = 3 ∧ b ≠ 3 ∧ c = 3 ∧ d = 3 ∧ x = 3 ∧ y = 3) ∨
    (a = 3 ∧ b = 3 ∧ c ≠ 3 ∧ d = 3 ∧ x = 3 ∧ y = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 3 ∧ d ≠ 3 ∧ x = 3 ∧ y = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 ∧ x ≠ 3 ∧ y = 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 ∧ x = 3 ∧ y ≠ 3) ∨
    (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 ∧ x = 3 ∧ y = 3) := by
  decide +kernel

theorem SingleBlock.fixes {u : Gauge} {A : Matrix (Fin 6) (Fin 6) ℂ} (s : SingleBlock u A)
    (f₁ : ∀ g, g ≠ 3 → ∀ i j, Equation u g 3 3 3 3 3 0 i j 0)
    (f₂ : ∀ g, g ≠ 3 → ∀ i j, Equation u 3 g 3 3 3 3 0 i 0 j)
    (f₃ : ∀ g, g ≠ 3 → ∀ i j, Equation u 3 3 g 3 3 3 i 0 0 j)
    (f₄ : ∀ g, g ≠ 3 → ∀ i j, Equation u 3 3 3 g 3 3 i 0 j 0)
    (f₅ : ∀ g, g ≠ 3 → ∀ i j, Equation u 3 3 3 3 g 3 0 0 i j)
    (f₆ : ∀ g, g ≠ 3 → ∀ i j, Equation u 3 3 3 3 3 g i j 0 0)
    (f₇ : ∀ i j k l, Equation u 3 3 3 3 3 3 i j k l) : Fixes u := by
  apply fixes_of_legal
  rintro a b c d x y i j k l ⟨p,q,r,t⟩
  have z {i : Fin 6} {m : ℕ} (e : i.val < m) (f : m ≤ 1) : i = 0 := by omega
  rcases shapes a b c d x y (Nat.zero_lt_of_lt p) (Nat.zero_lt_of_lt q)
      (Nat.zero_lt_of_lt r) (Nat.zero_lt_of_lt t) with
    ⟨ha,hb,hc,hd⟩|⟨ha,rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,hb,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,hc,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,hd,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,hx,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl,hy⟩|⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp [Equation,s.trivial _ _ _ ha,s.trivial _ _ _ hb,s.trivial _ _ _ hc,
      s.trivial _ _ _ hd,Matrix.one_apply]
  · rw [z p (thin_left ha _ _),z t (thin_left ha _ _)]
    exact f₁ a ha _ _
  · rw [z p (thin_mid hb _ _),z r (thin_left hb _ _)]
    exact f₂ b hb _ _
  · rw [z q (thin_mid hc _ _),z r (thin_mid hc _ _)]
    exact f₃ c hc _ _
  · rw [z q (thin_right hd _ _),z t (thin_right hd _ _)]
    exact f₄ d hd _ _
  · rw [z p (thin_right hx _ _),z q (thin_left hx _ _)]
    exact f₅ x hx _ _
  · rw [z r (thin_right hy _ _),z t (thin_mid hy _ _)]
    exact f₆ y hy _ _
  · exact f₇ i j k l

end CatLib.IzumiXu.Action
