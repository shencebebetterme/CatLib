/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:55:24 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.SymmetricGroup
public import CatLib.BraidGroup.Hecke.TensorAnnihilator

/-! # Row stabilizers of increasing words

A vector which transforms by a character under adjacent interchanges
preserving a word transforms by that character under the whole stabilizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.HeckeAlgebra.WordOperators

open Equiv AdjacentRelations
open scoped MonoidAlgebra
variable {n : ℕ}

theorem transposition_eq_swap (i : Fin (n-1)) :
    transposition n i = swap (posL i) (posR i) := by
  rw [transposition, dite_eq_left (by omega)]
  rfl

/-- Adjacent interchanges generate the stabilizer of a monotone word. -/
theorem mem_closure_stabilizer {I : Type*} [PartialOrder I] {r : Fin n → I}
    (hr : Monotone r) (π : Perm (Fin n)) (hπ : ∀ a, r (π a) = r a) :
    π ∈ Submonoid.closure {σ | ∃ i : Fin (n-1), r (posL i) = r (posR i) ∧
      σ = transposition n i} := by
  have wf : WellFounded fun π' π : Perm (Fin n) => sortWeight π < sortWeight π' :=
    have : IsTrans (Perm (Fin n)) fun π' π => sortWeight π < sortWeight π' :=
      ⟨fun _ _ _ h₁ h₂ => lt_trans h₂ h₁⟩
    have : Std.Irrefl fun π' π : Perm (Fin n) => sortWeight π < sortWeight π' :=
      ⟨fun _ => lt_irrefl _⟩
    Finite.wellFounded_of_trans_of_irrefl _
  induction π using wf.induction with
  | _ π ih =>
    by_cases h : IsRowSorted r π
    · have e : π = 1 := h.eq_of_comp_eq (fun _ _ he _ => he) (funext hπ)
      rw [e]
      exact one_mem _
    obtain ⟨i, hri, hlt⟩ := exists_descent_of_not_isRowSorted hr h
    set σ := swap (posL i) (posR i)
    have hw : sortWeight π < sortWeight (σ * π) := by
      rw [sortWeight_swap_mul (show (posR i).val = (posL i).val + 1 from rfl)]
      rw [Fin.lt_def] at hlt
      omega
    have hs : ∀ a, r (σ a) = r a := by
      intro a
      rcases eq_or_ne a (posL i) with rfl | h₁
      · rw [swap_apply_left, hri]
      rcases eq_or_ne a (posR i) with rfl | h₂
      · rw [swap_apply_right, hri]
      rw [swap_apply_of_ne_of_ne h₁ h₂]
    have hi := ih (σ * π) hw fun a => (hs _).trans (hπ a)
    have hh : σ * (σ * π) = π := by rw [← mul_assoc, swap_mul_self, one_mul]
    rw [← hh]
    exact mul_mem (Submonoid.subset_closure ⟨i, hri, (transposition_eq_swap i).symm⟩) hi

theorem stabilizer_action {I : Type*} [PartialOrder I] {r : Fin n → I}
    (hr : Monotone r) {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : k[Perm (Fin n)] →ₐ[k] Module.End k V) (χ : Perm (Fin n) →* k) (v : V)
    (hv : ∀ i : Fin (n-1), r (posL i) = r (posR i) →
      ρ (MonoidAlgebra.of k _ (transposition n i)) v = χ (transposition n i) • v)
    (π : Perm (Fin n)) (hπ : ∀ a, r (π a) = r a) :
    ρ (MonoidAlgebra.of k _ π) v = χ π • v := by
  have h := mem_closure_stabilizer hr π hπ
  clear hπ
  induction h using Submonoid.closure_induction with
  | mem σ hs =>
    obtain ⟨i, hi, rfl⟩ := hs
    exact hv i hi
  | one => rw [map_one, map_one, Module.End.one_apply, map_one, one_smul]
  | mul σ τ _ _ hs ht =>
    rw [map_mul, map_mul, Module.End.mul_apply, ht, map_smul, hs, smul_smul,
      map_mul, mul_comm]

end CatLib.HeckeAlgebra.WordOperators
