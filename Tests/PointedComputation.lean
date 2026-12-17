/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:07:31 +08:00
-/
import CatLib.TwoCategory.Pointed.Examples

/-! # Executable finite gauge calculations

Run with `lake env lean Tests/PointedComputation.lean`. Enumeration uses
the six concrete permutation labels, avoiding any chosen inverse.
-/

open CatLib CatLib.TwoCategory.Pointed
open CatLib.TwoCategory.Pointed.Binary
open CatLib.TwoCategory.Pointed.Symmetric

namespace PointedComputation

/-- Count the labels which fix the chosen flux under conjugation. -/
def size {G : Type*} [Group G] [DecidableEq G] {n : ℕ} (f : Fin n → G) (g : G) : ℕ :=
  (Finset.univ.filter fun i => f i * g = g * f i).card

theorem size_eq {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (f : Fin n → G) (e : Function.Bijective f) (g : G) :
    size f g = Nat.card (↥(Stab g)) := by
  let D := Finset.univ.filter fun i => f i * g = g * f i
  have mem (i : Fin n) : i ∈ D ↔ f i ∈ Stab g := by
    simp [D, Subgroup.mem_centralizer_singleton_iff]
  let equiv : ↥D ≃ ↥(Stab g) :=
    (Equiv.ofBijective f e).subtypeEquiv mem
  rw [← Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

def two : Fin 2 → Bit := ![1, .ofAdd 1]
def four : Fin 4 → Klein := ![1, e₁, e₂, e₁*e₂]

def cyclic := List.ofFn fun i => size two (two i)
def klein := List.ofFn fun i => size four (four i)
def permutations := List.ofFn fun i => size RankSix.permutationLabels (labels i)

theorem cyclic_eq (i : Fin 2) : size two (two i) = Nat.card (↥(Stab (two i))) :=
  size_eq _ (by constructor <;> decide) _

theorem klein_eq (i : Fin 4) : size four (four i) = Nat.card (↥(Stab (four i))) :=
  size_eq _ (by constructor <;> decide) _

theorem permutations_eq (i : Fin 3) :
    size RankSix.permutationLabels (labels i) = Nat.card (↥(Stab (labels i))) :=
  size_eq RankSix.permutationLabels RankSix.symmetricDegrees.bijective _

/-- For each flux, test the three nonidentity cyclic generators in order
`(1,0)`, `(0,1)`, `(1,1)`. -/
def tests := List.ofFn fun i => [e₁, e₂, e₁*e₂].map (allowed (four i))

#eval cyclic
#eval klein
#eval permutations
#eval tests

example : cyclic = [2, 2] := by decide
example : klein = [4, 4, 4, 4] := by decide
example : permutations = [6, 2, 3] := by decide
example : tests = [[true,true,true], [true,false,false], [true,true,false], [true,false,true]] :=
  by decide

#print axioms size_eq
#print axioms cyclic_eq
#print axioms klein_eq
#print axioms permutations_eq

end PointedComputation
