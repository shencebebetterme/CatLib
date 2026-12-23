/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:20:22 +08:00
-/
module

public import Mathlib.Data.PNat.Prime
public import CatLib.HopfAlgebra.HigherIndicators.PermutationMonoid

/-! # The monoid of positive sequences and its normalization -/

@[expose] public section
namespace CatLib.Sweedler

@[ext] structure Sequence where
  entries : List ℕ+

namespace Sequence

def head (s : Sequence) : ℕ+ := s.entries.headD 1

instance : One Sequence := ⟨⟨[]⟩⟩
instance : Mul Sequence := ⟨fun s t => ⟨s.entries.map (t.head * ·) ++ t.entries⟩⟩

theorem entries_mul (s t : Sequence) :
    (s*t).entries = s.entries.map (t.head * ·) ++ t.entries := rfl

theorem head_mul (s t : Sequence) : (s*t).head = s.head * t.head := by
  obtain ⟨_ | ⟨a,l⟩⟩ := s
  · exact (one_mul _).symm
  · exact mul_comm _ _

instance : Monoid Sequence where
  one_mul s := by ext; rfl
  mul_one s := by
    apply Sequence.ext
    simp [entries_mul, show (1 : Sequence).head = 1 from rfl,
      show (1 : Sequence).entries = [] from rfl]
  mul_assoc s t u := by
    apply Sequence.ext
    simp only [entries_mul, head_mul, List.map_append, List.map_map,
      List.append_assoc, Function.comp_def, ← mul_assoc, mul_comm u.head t.head]

def normalizeFrom (a : ℕ+) : List ℕ+ → List ℕ+
  | [] => []
  | b :: t => a.gcd b :: normalizeFrom (a.gcd b) t

def normalized (s : Sequence) : Sequence :=
  match s.entries with
  | [] => 1
  | a :: t => ⟨a :: normalizeFrom a t⟩

theorem scale_gcd (a b c : ℕ+) : (c*a).gcd (c*b) = c * a.gcd b :=
  Subtype.ext (Nat.gcd_mul_left c a b)

theorem normalize_append (a c : ℕ+) (s t : List ℕ+) :
    normalizeFrom (c*a) (s.map (c * ·) ++ c :: t) =
    (normalizeFrom a s).map (c * ·) ++ c :: normalizeFrom c t := by
  induction s generalizing a with
  | nil =>
    simp [normalizeFrom, PNat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right c a)]
  | cons b s ih => simp [normalizeFrom, scale_gcd, ih]

theorem normalized_mul (s t : Sequence) : normalized (s*t) = normalized s * normalized t := by
  obtain ⟨_ | ⟨a,l⟩⟩ := s
  · exact (one_mul _).symm
  obtain ⟨_ | ⟨b,r⟩⟩ := t
  · exact (congrArg normalized (mul_one _)).trans (mul_one _).symm
  apply Sequence.ext
  exact congrArg (List.cons (b*a)) (normalize_append a b l r)

def Normal (s : Sequence) := s.entries.IsChain (fun a b => b ∣ a)

theorem normal_normalized (s : Sequence) : (normalized s).Normal := by
  obtain ⟨_ | ⟨a,l⟩⟩ := s
  · exact List.isChain_nil
  change (a :: normalizeFrom a l).IsChain (fun a b => b ∣ a)
  induction l generalizing a with
  | nil => simp [normalizeFrom]
  | cons b l ih =>
    rw [normalizeFrom, List.isChain_cons_cons]
    exact ⟨PNat.gcd_dvd_left _ _, ih _⟩

theorem Normal.fixed {s : Sequence} (h : s.Normal) : normalized s = s := by
  obtain ⟨_ | ⟨a,l⟩⟩ := s
  · rfl
  change (a :: l).IsChain (fun a b => b ∣ a) at h
  suffices normalizeFrom a l = l from congrArg (fun t => Sequence.mk (a :: t)) this
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [List.isChain_cons_cons] at h
    rw [normalizeFrom, PNat.gcd_eq_right_iff_dvd.mpr h.1, ih b h.2]

def chains : Submonoid Sequence where
  carrier := {s | s.Normal}
  one_mem' := List.isChain_nil
  mul_mem' := by
    intro s t hs ht
    have e := normal_normalized (s*t)
    rwa [normalized_mul, Normal.fixed hs, Normal.fixed ht] at e

def normalize : Sequence →* chains where
  toFun s := ⟨normalized s, normal_normalized s⟩
  map_one' := rfl
  map_mul' s t := Subtype.ext (normalized_mul s t)

theorem normalize_chain (s : chains) : normalize s = s := Subtype.ext (Normal.fixed s.property)

end Sequence
end CatLib.Sweedler
