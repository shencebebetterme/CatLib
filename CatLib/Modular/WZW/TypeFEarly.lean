/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:00 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFContraction

/-! # Occurrence of four initial F₄ vector shifts

The three nontrivial cases use contractions of length one, two and
three. On the longest path the middle left lowering starts at weight
two, producing the quantum integer of order two.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType QuantumGroup QuantumGroup.Lusztig Chain
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "D" => DynkinType.quantumDatum F₄ k

private theorem one_ne (k : ℕ) (i : Fin 4) :
    quantumInteger ℂ ((F₄.quantumDatum k).param i) (↑(1 : ℕ)) ≠ 0 := by
  rw [Nat.cast_one,quantumInteger_one]
  exact one_ne_zero

theorem early_occurs (a : Weight .F₄ k) (x : Weight .F₄ (k+1)) (i : Fin 12)
    (he : x.degree = a.degree + eps i)
    (h : i = 0 ∨ (i = 1 ∧ a.val 3 = 1) ∨ (i = 2 ∧ a.val 2 = 1 ∧ a.val 3 = 0) ∨
      (i = 3 ∧ a.val 1 = 1 ∧ a.val 2 = 0 ∧ a.val 3 = 0))
    {m : ℕ} (f : Fin m → Weight .F₄ (k+1))
    (e : a.integrableModule ⊗ (vector hk).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x := by
  rcases h with rfl|⟨rfl,h₃⟩|⟨rfl,h₂,h₃⟩|⟨rfl,h₁,h₂,h₃⟩
  · exact (Partial.start a 0).finish he f e
  · obtain ⟨u,v,h⟩ := (Partial.start a 1).advance (by decide) (map_zero _) 1
      (congrArg Nat.cast h₃) (by decide) (one_ne k _)
    exact h.finish he f e
  · obtain ⟨u,v,h⟩ := (Partial.start a 2).advance (by decide) (map_zero _) 1
      (congrArg Nat.cast h₂) (by decide) (one_ne k _)
    obtain ⟨_,_,g⟩ := h.advance (by decide)
      (a.alcoveVector_highest.lower 3 1 (by omega)) 1
      (by change (a.val 3 : ℤ) + 1 = _; rw [h₃]; decide) (by decide) (one_ne k _)
    exact g.finish he f e
  · obtain ⟨u,v,h⟩ := (Partial.start a 3).advance (by decide) (map_zero _) 1
      (congrArg Nat.cast h₁) (by decide) (one_ne k _)
    have hz := (h.linked.highestAt (i := 3) (by decide)).lower_zero (m := 0)
      (by change (a.val 3 : ℤ) + 0 = _; rw [h₃]; decide) 1 (by decide)
    obtain ⟨_,_,g⟩ := h.advance (by decide)
      (a.alcoveVector_highest.lower 2 1 (by omega)) 2
      (by change (a.val 2 : ℤ) + 2 = _; rw [h₂]; decide) (by decide) (two_ne k)
    obtain ⟨_,_,l⟩ := g.advance (by decide) hz 1
      (by change (a.val 3 : ℤ) + 0 + 1 = _; rw [h₃]; decide) (by decide) (one_ne k _)
    exact l.finish he f e

end CatLib.WZW.TypeF
