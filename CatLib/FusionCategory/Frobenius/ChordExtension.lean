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
  packet : Gap p q
  inner : Gap m x ∨ Gap x m
  middle : Gap y m ∨ Gap m y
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

theorem extension_right (a : Gap p q) (b : q < y) (c : Gap y m) (d : Gap m x) (e : x < z) :
    Extension n r y x z m p q := by
  have l := a.lt
  have u := c.lt
  have w := d.lt
  refine ⟨a,.inl d,.inl c,(u.trans w).ne.symm,ne_of_lt e,by grind,?_,?_,?_⟩
  · intro i hi j hj
    have := c.out j
    have := d.out j
    unfold Separated
    grind
  · unfold Separated; grind
  intro H h hz
  have f (k : S) (hk : k < y) : T y x * (T m z * (T m k)⁻¹) * (T y x)⁻¹ ∈ H := by
    have t : CyclicFive (T y x) (T m z) (T x k) (T y z) (T m k) := by
      rw [both_swap n r x k,both_swap n r m k]
      exact (sorted_five ok hk u w e).rot
    exact t.conjugate H (h _ _ (by grind) (by grind)) (h _ _ (by grind) (by grind)) hz
      (h _ _ (by grind) (by grind))
  have h' := H.mul_mem (H.inv_mem (f p (l.trans b))) (f q b)
  exact (show (T y x * (T m z * (T m p)⁻¹) * (T y x)⁻¹)⁻¹ *
    (T y x * (T m z * (T m q)⁻¹) * (T y x)⁻¹) =
    T y x * packetStep n r p q m * (T y x)⁻¹ by unfold packetStep; group) ▸ h'

theorem extension_left (a : z < x) (b : Gap x m) (c : Gap m y) (d : y < p) (e : Gap p q) :
    Extension n r y x z m p q := by
  have l := b.lt
  have u := c.lt
  have w := e.lt
  refine ⟨e,.inr b,.inr c,(l.trans u).ne,(ne_of_lt a).symm,by grind,?_,?_,?_⟩
  · intro i hi j hj
    have := b.out j
    have := c.out j
    unfold Separated
    grind
  · unfold Separated; grind
  intro H h hz
  have f (k : S) (hk : y < k) : T y x * (T m k * (T m z)⁻¹) * (T y x)⁻¹ ∈ H := by
    have t : CyclicFive (T y x) (T m k) (T y z) (T x k) (T m z) := by
      rw [both_swap n r y x,both_swap n r y z,both_swap n r m z]
      exact (sorted_five ok a l u hk).rot
    exact t.conjugate H (h _ _ (by grind) (by grind)) hz (h _ _ (by grind) (by grind))
      (h _ _ (by grind) (by grind))
  have h' := H.mul_mem (f p d) (H.inv_mem (f q (d.trans w)))
  exact (show (T y x * (T m p * (T m z)⁻¹) * (T y x)⁻¹) *
    (T y x * (T m q * (T m z)⁻¹) * (T y x)⁻¹)⁻¹ =
    T y x * packetStep n r p q m * (T y x)⁻¹ by unfold packetStep; group) ▸ h'

end CatLib.Frobenius.External.Chord
