/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:21:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOmission

/-! # Transport of the omitted error by chords crossing its index -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "H" => seam (S := S) n r p q i
local notation "A" => commutant B p q

theorem seam_commute {g : G} (h : g ∈ O) (comm : Commute g (D i)) : g ∈ H := by
  rw [seam_iff]
  exact ⟨h,by rw [mul_assoc,comm.eq,inv_mul_cancel_left]; exact h⟩

theorem seam_uncrossed (ok : S ⊆ Finset.Icc 1 n) {a d : S} (ai : a ≠ i) (di : d ≠ i)
    (u : Separated a d i p) (v : Separated a d i q) : T a d ∈ H :=
  seam_commute (away_twist ai di)
    ((commute_of_separated ok u).mul_right (commute_of_separated ok v).inv_right)

theorem seam_crossed (ok : S ⊆ Finset.Icc 1 n) {a d : S} (pq : p < q) (qa : q < a)
    (ai : a < i) (id : i < d) : (D a * (D d)⁻¹)⁻¹ * T a d ∈ H := by
  have ip := (pq.trans (qa.trans ai)).ne'
  have iq := (qa.trans ai).ne'
  have ha : D a ∈ O := away_motion ip iq ai.ne
  have hd : D d ∈ O := away_motion ip iq id.ne'
  have ht : T a d ∈ O := away_twist ai.ne id.ne'
  have law : T a d * D i * (T a d)⁻¹ =
      D a * (D d)⁻¹ * D i * (D a)⁻¹ * D d :=
    crossing_motion ok (.inr (.inr (.inr ⟨pq,qa,ai,id⟩)))
  rw [seam_iff]
  refine ⟨(O).mul_mem ((O).inv_mem ((O).mul_mem ha ((O).inv_mem hd))) ht,?_⟩
  have eq : (D i)⁻¹ * ((D a * (D d)⁻¹)⁻¹ * T a d) * D i = (D a)⁻¹ * D d * T a d := by
    calc
      _ = (D i)⁻¹ * (D a * (D d)⁻¹)⁻¹ * (T a d * D i * (T a d)⁻¹) * T a d := by group
      _ = _ := by rw [law]; group
  rw [eq]
  exact (O).mul_mem ((O).mul_mem ((O).inv_mem ha) hd) ht

theorem crossed_transport (ok : S ⊆ Finset.Icc 1 n) {a d : S} (pq : p < q) (qa : q < a)
    (ai : a < i) (id : i < d) {v : B} (hv : v ∈ seamFixed B p q i) :
    B.ρ (T a d) v = B.ρ (D a * (D d)⁻¹) v := by
  have e := seamFixed_iff.mp hv _ (seam_crossed ok pq qa ai id)
  rw [map_mul,End.mul_apply] at e
  exact (B.ρ.self_inv_apply _ _).symm.trans (congrArg (B.ρ (D a * (D d)⁻¹)) e)


end CatLib.Frobenius.External.Chord.PacketTest
