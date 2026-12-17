/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:22:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DoubleEdgeTerms
public import CatLib.HopfAlgebra.Quantum.WeylOffDiagonal

/-! # Specializing the Weyl formulas

Two expressions are related if they come from a common element of
Lusztig's integral form. This gives a compositional way to specialize
equalities in the generic algebra even when no generic algebra
homomorphism to the specialized algebra exists.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset
open LaurentPolynomial (T)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
local notation "G" => generic D

/-- A generic and a specialized element have a common integral lift. -/
def Specializes (x : U (generic D)) (y : Specialized D) : Prop :=
  ∃ u : integral D, (integral D).val u = x ∧ specialize D u = y

namespace Specializes
variable {x z : U (generic D)} {y w : Specialized D}

/-- Equal generic expressions specialize to equal expressions. -/
theorem eq (h : Specializes x y) (g : Specializes z w) (e : x = z) : y = w := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := g
  exact congrArg (specialize D) (Subtype.ext e)

theorem mul (h : Specializes x y) (g : Specializes z w) : Specializes (x*z) (y*w) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := g
  exact ⟨u*v, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : Specializes x y) (n : ℕ) : Specializes (x^n) (y^n) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨u^n, map_pow _ _ _, map_pow _ _ _⟩

theorem sum {α : Type*} {s : Finset α} {f : α → U G} {g : α → Specialized D}
    (h : ∀ j ∈ s, Specializes (f j) (g j)) :
    Specializes (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  unfold Specializes at h
  choose! u hu using h
  refine ⟨∑ j ∈ s, u j, ?_, ?_⟩
  · rw [map_sum]
    exact sum_congr rfl fun j hj => (hu j hj).1
  · exact (map_sum (specialize D) u s).trans (sum_congr rfl fun j hj => (hu j hj).2)

theorem signedWeight (h : Specializes x y) (i : ι) (a : ℤ) (n : ℕ) :
    Specializes ((-weight ((G).param i) a)^n • x) ((-weight (D.param i) a)^n • y) := by
  obtain ⟨u,rfl,rfl⟩ := h
  refine ⟨(-(T (D.d i * a) : Coeff))^n • u, ?_, ?_⟩
  · rw [map_smul, ← IsScalarTower.algebraMap_smul Frac, map_pow, map_neg,
      map_local_weight _ _ generic_weight]
    rfl
  · rw [specialize_smul, map_pow, map_neg, map_local_weight _ _ (eval_weight _)]
    rfl

variable (D)

theorem power (s : Half) (i : ι) (n : ℕ) :
    Specializes (divided D s i n) (dp D s i n) := ⟨Lusztig.power D s i n,rfl,rfl⟩

theorem torus (i : ι) : Specializes (K G i) (specialize D (Lusztig.torus D i)) :=
  ⟨Lusztig.torus D i,rfl,rfl⟩

theorem torusInv (i : ι) : Specializes (Kinv G i) (specialize D (Lusztig.torusInv D i)) :=
  ⟨Lusztig.torusInv D i,rfl,rfl⟩

theorem self (i : ι) (s : Half) (n : ℕ) :
    Specializes (reflectedSelf D i s n) (reflectedDP D i s i n) := by
  rw [reflectedDP.eq_def, ite_eq_left rfl]
  cases s
  · exact ((power D .neg i n).mul ((torusInv D i).pow n)).signedWeight i (1+n) n
  · exact ((power D .pos i n).mul ((torus D i).pow n)).signedWeight i (-1+n) n

theorem off {i j : ι} (hij : i ≠ j) (s : Half) (n : ℕ) :
    Specializes (reflectedOff D i s j n) (reflectedDP D i s j n) := by
  cases s
  · rw [reflectedDP_pos D hij]
    simp only [reflectedOff, higherAdjoint, sub_self, zero_add]
    apply signedWeight
    exact sum fun b _ => (((power D .pos i _).mul (power D .pos j n)).mul
      (power D .pos i b)).signedWeight i 1 b
  · rw [reflectedDP_neg D hij]
    simp only [reflectedOff, higherAdjoint, sub_self, zero_add, one_pow, one_smul]
    exact sum fun b _ => (((power D .neg i _).mul (power D .neg j n)).mul
      (power D .neg i b)).signedWeight i 1 b

end Specializes
end CatLib.QuantumGroup.Lusztig
