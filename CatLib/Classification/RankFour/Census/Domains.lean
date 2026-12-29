/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Signs

/-! # Coefficient domains for the self-dual rank-four census

A search uses the integral tensor parameters of CatLib. Ordinary tables use a
common interval. Each signed coefficient uses the interval and parity of its
own ordinary multiplicity, as in §11 of Palcoux, hexagon:2611.00645v1.
-/

@[expose] public section

namespace CatLib.RankFour.Census

open CatLib.RankFour

deriving instance DecidableEq, Repr for Parameters

instance (p : Parameters) : Decidable p.equations := by
  unfold Parameters.equations SelfDualEquations
  infer_instance

/-- A separate finite domain for each entry of the symmetric tensor. -/
structure Domains where
  a : List ℤ
  b : List ℤ
  c : List ℤ
  d : List ℤ
  e : List ℤ
  f : List ℤ
  g : List ℤ
  h : List ℤ
  i : List ℤ
  j : List ℤ

def Domains.Admits (D : Domains) (p : Parameters) : Prop :=
  p.a ∈ D.a ∧ p.b ∈ D.b ∧ p.c ∈ D.c ∧ p.d ∈ D.d ∧ p.e ∈ D.e ∧
  p.f ∈ D.f ∧ p.g ∈ D.g ∧ p.h ∈ D.h ∧ p.i ∈ D.i ∧ p.j ∈ D.j

def ordinaryDomains (bound : ℕ) : Domains :=
  let s := (List.range (bound+1)).map Int.ofNat
  ⟨s,s,s,s,s,s,s,s,s,s⟩

/-- Net multiplicities of two lifts whose ordinary multiplicities add to `n`. -/
def signedEntries (n : ℤ) : List ℤ :=
  ((List.range (n.toNat+1)).map fun (k : ℕ) => 2 * (k : ℤ) - n).filter (fun z => decide (|z| ≤ n))

theorem mem_signedEntries {z n : ℤ} :
    z ∈ signedEntries n ↔ |z| ≤ n ∧ Even (n + z) := by
  simp only [signedEntries, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, _, rfl⟩, h⟩
    exact ⟨h, (k : ℤ), by omega⟩
  · rintro ⟨h, k, hk⟩
    have hl := (abs_le.mp h).1
    have hu := (abs_le.mp h).2
    refine ⟨⟨k.toNat, List.mem_range.mpr ?_, ?_⟩, h⟩ <;> omega

def signedDomains (p : Parameters) : Domains :=
  ⟨signedEntries p.a, signedEntries p.b, signedEntries p.c, signedEntries p.d,
   signedEntries p.e, signedEntries p.f, signedEntries p.g, signedEntries p.h,
   signedEntries p.i, signedEntries p.j⟩

end CatLib.RankFour.Census
