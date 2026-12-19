/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:11:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketEquations

/-! # Transport of a simultaneous right hand side by the remaining twists -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q

open Defect
local notation "T" => bothEnds (S := S) n r
variable {B} {a d : S} (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q)
    (first : ∀ i : S, p ≤ i) (qa : q < a) (ad : a < d)
include ok pq first qa ad

/-- Conjugation by a twist in the remaining marks preserves the
property of sending one given point to another. -/
theorem crossed (b : cocycles₁ B) (y z : B)
    (h : ∀ i ∈ active p q, transform b (D i) y = z)
    (i : S) (hi : i ∈ active p q) :
    transform b (T a d * D i * (T a d)⁻¹) y = z := by
  have lt := pq.lt
  have qi : q < i := by
    have := pq.out i
    have := first i
    simp only [active,Finset.mem_erase] at hi
    grind
  by_cases across : a < i ∧ i < d
  · have cross : T a d * D i * (T a d)⁻¹ =
        D a * (D d)⁻¹ * D i * (D a)⁻¹ * D d :=
      crossing_motion ok (.inr (.inr (.inr ⟨lt,qa,across.1,across.2⟩)))
    have ha := h a (by simp [active,qa.ne',(lt.trans qa).ne'])
    have hd := h d (by simp [active,(qa.trans ad).ne',(lt.trans (qa.trans ad)).ne'])
    have inv (j : S) (e : transform b (D j) y = z) :
        (transform b (D j))⁻¹ z = y := by rw [← e]; simp
    rw [cross]
    simp only [map_mul,map_inv,Equiv.Perm.mul_apply,hd,inv a ha,h i hi,inv d hd,ha]
  have comm : Commute (T a d) (D i) := by
    unfold packetStep
    exact (commute_of_separated ok (by unfold Separated; grind)).mul_right
      (commute_of_separated ok (by unfold Separated; grind)).inv_right
  rw [comm.eq,mul_inv_cancel_right]
  exact h i hi

theorem difference_value (b : cocycles₁ B) (y z : B)
    (h : ∀ i ∈ active p q, transform b (D i) y = z) :
    B.ρ (T a d)⁻¹ (z-y) - (z-y) ∈ allValues B p q := by
  let g := T a d
  have move (i : S) (hi : i ∈ active p q) :
      transform b (D i) (transform b g⁻¹ y) = transform b g⁻¹ z := by
    have eq : transform b (g * D i * g⁻¹) y = z := crossed ok pq first qa ad b y z h i hi
    rw [← eq,← Equiv.Perm.mul_apply,← map_mul,← Equiv.Perm.mul_apply,← map_mul]
    congr 2
    group
  refine ⟨transform b g⁻¹ y - y,fun i hi => ?_⟩
  rw [← difference b,move i hi,h i hi,← difference b]
  change transform b g⁻¹ z - z - (transform b g⁻¹ y - y) =
    transform b g⁻¹ z - transform b g⁻¹ y - (z-y)
  abel

end CatLib.Frobenius.External.Chord.PacketTest
