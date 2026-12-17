/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:01:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Symmetrizer
public import CatLib.GroupTheory.AdjacentPermutation
public import Mathlib.CategoryTheory.Endomorphism

/-! # Permutations of an iterated endofunctor

An involutive Yang–Baxter crossing gives a genuine symmetric group action
on every power. The index zero refers to the two outermost applications
of the endofunctor. The order of composition agrees with Mathlib's
endomorphism monoid and permutation multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvolutiveCrossing
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {T : C ⥤ C} (s : InvolutiveCrossing T) (V : C)

/-- The adjacent interchange at depth `i`. -/
def adjacent : (n : ℕ) → ℕ → (power T V n ⟶ power T V n)
  | 0, _ => 𝟙 _
  | n+1, i+1 => T.map (adjacent n i)
  | 1, 0 => 𝟙 _
  | n+2, 0 => s.swap (power T V n)

theorem adjacent_mem (n i : ℕ) (hi : i+1 < n) : s.Adjacent V n (s.adjacent V n i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases n with
      | zero => omega
      | succ n => exact Adjacent.head n
    | succ i => exact Adjacent.next (ih i (by omega))

theorem adjacent_square (n i : ℕ) (hi : i+1 < n) :
    s.adjacent V n i ≫ s.adjacent V n i = 𝟙 _ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases n with
      | zero => omega
      | succ n => exact s.square _
    | succ i =>
      rw [adjacent, ← T.map_comp, ih i (by omega), T.map_id]

theorem adjacent_braid (n i : ℕ) (hi : i+2 < n) :
    s.adjacent V n i ≫ s.adjacent V n (i+1) ≫ s.adjacent V n i =
      s.adjacent V n (i+1) ≫ s.adjacent V n i ≫ s.adjacent V n (i+1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [add_comm 2 m]
      exact s.braid (power T V m)
    | succ i =>
      change T.map (s.adjacent V n i) ≫ T.map (s.adjacent V n (i+1)) ≫ T.map (s.adjacent V n i) =
        T.map (s.adjacent V n (i+1)) ≫ T.map (s.adjacent V n i) ≫ T.map (s.adjacent V n (i+1))
      simp only [← T.map_comp, ih i (by omega)]

theorem adjacent_distant (n i j : ℕ) (hij : i+1 < j) (hj : j+1 < n) :
    s.adjacent V n i ≫ s.adjacent V n j = s.adjacent V n j ≫ s.adjacent V n i := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
      rw [add_comm 2 l]
      exact (s.natural (s.adjacent V m l)).symm
    | succ i =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      change T.map (s.adjacent V n i) ≫ T.map (s.adjacent V n l) =
        T.map (s.adjacent V n l) ≫ T.map (s.adjacent V n i)
      rw [← T.map_comp, ← T.map_comp, ih i l (by omega) (by omega)]

theorem adjacent_relations (n : ℕ) :
    AdjacentRelations n (fun i => End.of (s.adjacent V n i)) where
  square i hi := End.ext (s.adjacent_square V n i hi)
  braid i hi := End.ext (s.adjacent_braid V n i hi)
  distant i j hij hj := End.ext (s.adjacent_distant V n i j hij hj).symm

/-- The full permutation action on the iterated endofunctor. -/
def permutationAction (n : ℕ) : Equiv.Perm (Fin n) →* End (power T V n) :=
  (s.adjacent_relations V n).extension

theorem permutationAction_adjacent (n i : ℕ) (hi : i+1 < n) :
    (s.permutationAction V n (AdjacentRelations.transposition n i)).asHom = s.adjacent V n i :=
  congrArg End.asHom ((s.adjacent_relations V n).extension_transposition i hi)

end CatLib.InvolutiveCrossing
