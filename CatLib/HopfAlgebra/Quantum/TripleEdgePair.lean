/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:35:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TripleEdgeCross
public import CatLib.HopfAlgebra.Quantum.TripleEdgeTop

/-! # Changing both generators across a triple edge -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.Edge
open MulOpposite DoubleEdge
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (q p : kˣ) (x y B H : R)

namespace Middle

/-- The positive expression left after removing the opposite generator. -/
def value (a : ℕ) : R :=
  if a = 3 then (quantumFactorial q 2)⁻¹ • adString q⁻¹ (-3) x y 2
  else adString p⁻¹ (-1) (bracket (weight q 1) x y) y 2

theorem first (h : Action q x y B H 1) (h₁ : quantumInteger k q 1 = 1) :
    bracket (weight q 1) (DoubleEdge.root q x y 1) B = weight q 2 • y := by
  have he := DoubleEdge.first q x y B H h
  rw [Nat.cast_one, show (2 : ℤ)-1 = 1 by decide, h₁, mul_one] at he
  rw [root_one q x y h₁, he]

private theorem lower_one (h : Action q x y B H 1) (h₁ : quantumInteger k q 1 = 1) :
    serre q 1 B (DoubleEdge.root q x y 1) = 0 := by
  rw [serre, Nat.cast_one]
  apply lower_step q B _ (-1) (weight q 2) y 1
  · rw [neg_neg, first q x y B H h h₁]
  · exact lower_end q B y 1 h.other

private theorem lower_three (h : Action q x y B H 3)
    (he : bracket (weight q 3) (DoubleEdge.root q x y 3) B =
      weight q 2 • ((quantumFactorial q 2)⁻¹ • adString q⁻¹ (-3) x y 2))
    (h₁ : quantumInteger k q 1 = 1) (hn : ∀ n, quantumFactorial q n ≠ 0) :
    serre q 3 B (DoubleEdge.root q x y 3) = 0 := by
  have hf := TripleEdge.second q x y B H h h₁ hn
  have hg := DoubleEdge.first q x y B H h
  rw [Nat.cast_ofNat, show (2 : ℤ)-3 = -1 by decide] at hg
  rw [serre, Nat.cast_ofNat]
  apply lower_step q B _ (-3) (weight q 2) _ 3 (by rw [neg_neg]; exact he)
  rw [show (-3 : ℤ)+2 = -1 by decide]
  apply lower_step q B _ (-1) (weight q 2 * quantumInteger k q 2) _ 2
    (by rw [neg_neg]; exact hf)
  rw [show (-1 : ℤ)+2 = 1 by decide]
  apply lower_step q B _ 1 (weight q 2 * quantumInteger k q 3) _ 1 hg
  exact lower_end q B y 3 h.other

theorem pair {a b : ℕ} (h : Action q x y B H a)
    (hp : weight q a = weight p b) (hm : a*b = 3)
    (hs : serre q a x y = 0) (ht : serre p b y x = 0)
    (h₁ : quantumInteger k q 1 = 1) (hn : ∀ n, quantumFactorial q n ≠ 0) :
    serre p b (DoubleEdge.root q x y a) B = 0 ∧
    serre q a B (DoubleEdge.root q x y a) = 0 ∧
    adString p⁻¹ (-(b : ℤ)) (DoubleEdge.root q x y a) B b =
      weight q 2 • value q p x y a := by
  have alt : a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1 := by
    have ha := Nat.le_of_dvd (by decide : 0 < 3) (show a ∣ 3 from ⟨b, hm.symm⟩)
    interval_cases a <;> omega
  rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [Nat.cast_one, Nat.cast_ofNat] at hp
    obtain ⟨hA,he⟩ := TripleEdge.long q p x y B H h hp hs ht h₁ hn
    refine ⟨hA, lower_one q x y B H h h₁, ?_⟩
    rw [Nat.cast_ofNat, he, root_one q x y h₁, value, ite_eq_right (by decide)]
  · rw [Nat.cast_one, Nat.cast_ofNat] at hp
    obtain ⟨hA,he⟩ := TripleEdge.short q p x y B H h hp.symm hs ht h₁ hn
    refine ⟨hA, lower_three q x y B H h ?_ h₁ hn, ?_⟩
    · rw [adString_succ, adString_zero, Nat.cast_zero, mul_zero, add_zero, weight_inv,
        neg_neg, ← hp] at he
      exact he
    · rw [Nat.cast_one, he, value, ite_eq_left rfl]

theorem reflection {a b : ℕ} (h : Action p y x B H b)
    (hp : weight q a = weight p b) (hm : a*b = 3)
    (hs : serre q a x y = 0) (ht : serre p b y x = 0)
    (h₁ : quantumInteger k p 1 = 1) (hn : ∀ n, quantumFactorial p n ≠ 0)
    (c d : k) (hc : c^2*d = weight p (-2)) :
    value q p ((c^b) • DoubleEdge.root p y x b) (d • B) a =
      unop (value q p (op x) (op y) a) := by
  have alt : a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1 := by
    have ha := Nat.le_of_dvd (by decide : 0 < 3) (show a ∣ 3 from ⟨b, hm.symm⟩)
    interval_cases a <;> omega
  rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [Nat.cast_one, Nat.cast_ofNat] at hp
    have he := (TripleEdge.short p q y x B H h hp ht hs h₁ hn).2
    rw [adString_succ, adString_zero, Nat.cast_zero, mul_zero, add_zero, weight_inv,
      neg_neg] at he
    rw [value, value, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact long q p x y B c d hp hc h₁ (hn 2) he (TripleEdge.second p y x B H h h₁ hn)
  · rw [Nat.cast_one, Nat.cast_ofNat] at hp
    rw [value, value, ite_eq_left rfl, ite_eq_left rfl, unop_smul]
    exact congrArg ((quantumFactorial q 2)⁻¹ • ·)
      (short q p x y B c d hp.symm hc h₁ (first p y x B H h h₁))

end Middle
end CatLib.QuantumGroup.Lusztig.Edge
