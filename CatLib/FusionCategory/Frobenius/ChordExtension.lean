/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:06:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketNormal

/-! # Conjugating the opposite packet step at a short diagonal -/

@[expose] public section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ} {p q y m x z : S}
local notation "T" => bothEnds (S := S) n r
local notation "P" => orderedMoving (n := n) r 1 S

theorem CyclicFive.conjugate {G : Type} [Group G] {a b c d e : G}
    (h : CyclicFive a b c d e) (H : Subgroup G)
    (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H) (he : e ∈ H) :
    a * (b*e⁻¹) * a⁻¹ ∈ H := by
  rw [h.push]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hd hc) (H.mul_mem hb (H.inv_mem he)))
    (H.inv_mem hd)) (H.inv_mem hc)

structure Extension (n r : ℕ) (y x z m p q : S) : Prop where
  packet : CyclicGap p q
  middle_ne : m ≠ y
  distinct : x ≠ y
  apart : x ≠ z
  out : ∀ i, i = p ∨ i = q → i ≠ y ∧ i ≠ x ∧ i ≠ z
  near : ∀ i, i = p ∨ i = q → ∀ j, j ≠ m → Separated j i y x
  far : ∀ i, i = p ∨ i = q → Separated z i y x
  push : ∀ H : Subgroup (orderedMoving (n := n) r 1 S),
    (∀ i j, i ≠ y → j ≠ y → bothEnds n r i j ∈ H) → bothEnds n r y z ∈ H →
    bothEnds n r y x * packetStep n r p q m * (bothEnds n r y x)⁻¹ ∈ H

variable (ok : S ⊆ Finset.Icc 1 n)
include ok

theorem extension_forward (a : Gap p q) (c : Gap y m) (d : Gap m x)
    (ord : (q < y ∧ x < z) ∨ (x < z ∧ z < p) ∨ (z < p ∧ q < y)) :
    Extension n r y x z m p q := by
  have l := a.lt
  have u := c.lt
  have w := d.lt
  refine ⟨.inl a,u.ne.symm,(u.trans w).ne.symm,by grind,by grind,?_,?_,?_⟩
  · intro i hi j hj
    have := c.out j
    have := d.out j
    unfold Separated
    grind
  · unfold Separated; grind
  intro H h hz
  have f (k : S) (hk : k = p ∨ k = q) : T y x * (T m z * (T m k)⁻¹) * (T y x)⁻¹ ∈ H := by
    have t : CyclicFive (T y x) (T m z) (T x k) (T y z) (T m k) := by
      rcases ord with h|h|h
      · rw [both_swap n r x k,both_swap n r m k]
        exact (sorted_five ok (by grind) u w h.2).rot
      · exact sorted_five ok u w h.1 (by grind)
      exact circle_five ok (.inr (.inr (.inr ⟨by grind,by grind,u,w⟩)))
    exact t.conjugate H (h _ _ (by grind) (by grind)) (h _ _ (by grind) (by grind)) hz
      (h _ _ (by grind) (by grind))
  have h' := H.mul_mem (H.inv_mem (f p (.inl rfl))) (f q (.inr rfl))
  exact (show (T y x * (T m z * (T m p)⁻¹) * (T y x)⁻¹)⁻¹ *
    (T y x * (T m z * (T m q)⁻¹) * (T y x)⁻¹) =
    T y x * packetStep n r p q m * (T y x)⁻¹ by unfold packetStep; group) ▸ h'

theorem extension_right (a : Gap p q) (b : q < y) (c : Gap y m) (d : Gap m x) (e : x < z) :
    Extension n r y x z m p q :=
  extension_forward ok a c d (.inl ⟨b,e⟩)

theorem extension_backward (a : z < x) (b : Gap x m) (c : Gap m y)
    (d : y < p ∨ q < z) (e : Gap p q) :
    Extension n r y x z m p q := by
  have l := b.lt
  have u := c.lt
  have w := e.lt
  refine ⟨.inl e,u.ne,(l.trans u).ne,(ne_of_lt a).symm,by grind,?_,?_,?_⟩
  · intro i hi j hj
    have := b.out j
    have := c.out j
    unfold Separated
    grind
  · unfold Separated; grind
  intro H h hz
  have f (k : S) (hk : k = p ∨ k = q) : T y x * (T m k * (T m z)⁻¹) * (T y x)⁻¹ ∈ H := by
    have t : CyclicFive (T y x) (T m k) (T y z) (T x k) (T m z) := by
      rw [both_swap n r y x]
      rcases d with h|h
      · rw [both_swap n r y z,both_swap n r m z]
        exact (sorted_five ok a l u (by grind)).rot
      exact circle_five ok (.inr (.inr (.inr ⟨by grind,a,l,u⟩)))
    exact t.conjugate H (h _ _ (by grind) (by grind)) hz (h _ _ (by grind) (by grind))
      (h _ _ (by grind) (by grind))
  have h' := H.mul_mem (f p (.inl rfl)) (H.inv_mem (f q (.inr rfl)))
  exact (show (T y x * (T m p * (T m z)⁻¹) * (T y x)⁻¹) *
    (T y x * (T m q * (T m z)⁻¹) * (T y x)⁻¹)⁻¹ =
    T y x * packetStep n r p q m * (T y x)⁻¹ by unfold packetStep; group) ▸ h'

theorem extension_left (a : z < x) (b : Gap x m) (c : Gap m y) (d : y < p) (e : Gap p q) :
    Extension n r y x z m p q :=
  extension_backward ok a b c (.inl d) e

end CatLib.Frobenius.External.Chord
