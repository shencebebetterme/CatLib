/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:28:40 +08:00
-/
module

public import CatLib.FusionRing.Table.Laws
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

/-! # Finite search over signed fusion tensors

A product with unsigned multiplicity m can have signed multiplicity
m−2k for exactly the m+1 choices of k from 0 to m. The entrywise
product of these domains is finite for every numbered fusion table.
Associativity and any additional certified tests can then be evaluated.
-/

@[expose] public section
namespace CatLib.SignedTensorSearch
open Finset

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → ℤ

/-- Enumerate all signed entries at an unsigned multiplicity. -/
def entries (m : ℕ) : Finset ℤ :=
  (Finset.range (m+1)).image fun (k : ℕ) => (m:ℤ)-2*k

theorem mem_entries {m : ℕ} {z : ℤ} :
    z ∈ entries m ↔ |z| ≤ (m:ℤ) ∧ z ≡ (m:ℤ) [ZMOD 2] := by
  simp only [entries,Finset.mem_image,Finset.mem_range,abs_le]
  change (∃ k : ℕ, k<m+1 ∧ (m:ℤ)-2*k=z) ↔ (-↑m ≤ z ∧ z ≤ ↑m) ∧ z%2=(m:ℤ)%2
  constructor
  · rintro ⟨k,h,rfl⟩
    omega
  · rintro ⟨⟨lo,hi⟩,par⟩
    exact ⟨(((m:ℤ)-z)/2).toNat,by omega,by omega⟩

/-- Cartesian product of all entry domains. -/
def tensors {n : ℕ} (N : FusionTable n) : Finset (Tensor n) :=
  Fintype.piFinset fun i => Fintype.piFinset fun j => Fintype.piFinset fun k => entries (N i j k)

theorem mem_tensors {n : ℕ} {N : FusionTable n} {T : Tensor n} :
    T ∈ tensors N ↔ ∀ i j k, |T i j k| ≤ (N i j k:ℤ) ∧ T i j k ≡ (N i j k:ℤ) [ZMOD 2] := by
  simp only [tensors,Fintype.mem_piFinset,mem_entries]

def Associative {n : ℕ} (T : Tensor n) : Prop :=
  ∀ i j k l, ∑ a, T i j a*T a k l = ∑ a, T j k a*T i a l

instance {n : ℕ} (T : Tensor n) : Decidable (Associative T) := by unfold Associative; infer_instance

/-- The signs at the three tensor vertices make every multiplicity
ordinary for some single choice of signs on the basis. -/
def Saturated {n : ℕ} (N : FusionTable n) (T : Tensor n) : Prop :=
  ∃ b : Fin n → Bool, ∀ i j k, (if b i then (-1:ℤ) else 1)*(if b j then -1 else 1)*
    (if b k then -1 else 1)*T i j k=N i j k

set_option synthInstance.maxSize 1024 in
instance {n : ℕ} (N : FusionTable n) (T : Tensor n) : Decidable (Saturated N T) := by
  unfold Saturated; infer_instance

/-- Associative candidates passing a user-specified finite test. -/
def candidates {n : ℕ} (N : FusionTable n) (test : Tensor n → Bool) : Finset (Tensor n) :=
  (tensors N).filter fun T => Associative T ∧ test T=true

/-- Soundness and completeness, including every sign choice and the
unbounded range of possible multiplicities in the input table. -/
theorem mem_candidates {n : ℕ} {N : FusionTable n} {test : Tensor n → Bool} {T : Tensor n} :
    T ∈ candidates N test ↔
      (∀ i j k, |T i j k| ≤ (N i j k:ℤ) ∧ T i j k ≡ (N i j k:ℤ) [ZMOD 2]) ∧
        Associative T ∧ test T=true := by simp only [candidates,Finset.mem_filter,mem_tensors]

/-- Counterexamples which survive all numerical tests and cannot be
re-signed to the ordinary tensor. -/
def obstructions {n : ℕ} (N : FusionTable n) (test : Tensor n → Bool) : Finset (Tensor n) :=
  (candidates N test).filter fun T => ¬ Saturated N T

theorem obstructions_empty_iff {n : ℕ} (N : FusionTable n) (test : Tensor n → Bool) :
    obstructions N test = ∅ ↔ ∀ T ∈ candidates N test, Saturated N T := by
  classical
  simp [obstructions,Finset.filter_eq_empty_iff]

end CatLib.SignedTensorSearch
