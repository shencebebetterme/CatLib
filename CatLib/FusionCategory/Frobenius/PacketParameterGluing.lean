/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:29:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketParameters

/-! # A two-subgroup gluing test for ordered boundary detection -/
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

local notation "F" => incident (S := S) n r i

variable {B} {b : cocycles₁ B} {y z : B}

/-- Gluing the two primitives requires a change by a fixed vector on
each side. Generation then gives a primitive for the entire group. -/
theorem glue_iff (a : O ≤ fixesNegative b z) (d : F ≤ fixesNegative b y) :
    z - y ∈ adjustments B i ↔ H1π B b = 0 := by
  rw [H1π_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp h
    have join : z-u = y+v := by
      have : u + v = z - y := e
      rw [sub_eq_iff_eq_add.mp this.symm]
      abel
    have cover : O ⊔ F ≤ fixesNegative b (z-u) := by
      apply sup_le
      · intro g hg
        have hz : B.ρ g z - z = b g := a hg
        change B.ρ _ _ - _ = _
        rw [map_sub,(invariantsOn_iff B).mp hu _ hg,sub_sub_sub_cancel_right,hz]
      rw [join]
      intro g hg
      have hy : B.ρ g y - y = b g := d hg
      change B.ρ _ _ - _ = _
      rw [map_add,(invariantsOn_iff B).mp hv _ hg,add_sub_add_right_eq_sub,hy]
    rw [two_subgroups] at cover
    exact ⟨z-u,funext fun g => cover (Subgroup.mem_top g)⟩
  rintro ⟨t,ht⟩
  have primitive (K : Subgroup G) : K ≤ fixesNegative b t := fun g _ => congrFun ht g
  have u := fixed_difference a (primitive O)
  have v := fixed_difference (primitive F) d
  rw [inf_idem] at u v
  exact Submodule.mem_sup.mpr ⟨_,u,_,v,sub_add_sub_cancel _ _ _⟩

theorem strict_parameters {x : S → B} (w : WindowWitness B b x) (i : S) :
    ¬ parameters B i ≤ adjustments B i := by
  obtain ⟨v,hv⟩ := incident_primitive w i
  exact fun le => w.fail ((glue_iff (away_primitive w i) hv).mp (le (parameter_mem w hv)))

theorem detect_parameters [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (le : parameters B i ≤ adjustments B i) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  exact strict_parameters (B := B) (b := b) (x := x) ⟨hr,ok,size,irr,loc,fail,hx⟩ i le


end CatLib.Frobenius.External.Chord.PacketTest
