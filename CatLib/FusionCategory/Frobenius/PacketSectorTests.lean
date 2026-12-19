/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:56:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSectorBound

/-! # Distinct fixed spaces on each fan and tests on each simple packet summand -/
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
local notation "T" => bothEnds (S := S) n r
open Defect
variable {W : Type} [AddCommGroup W] [Module ℂ W]

open Sphere.Four (mean_fixes)

/-- For every adjacent pair of spokes, their fixed spaces differ even on
the common fixed space of the twists away from c commuting with both. -/
def DifferentFans : Prop :=
  ∀ p q : S, CyclicGap p q → ∀ c ∈ active p q,
    sector B c p q ≠ ⊥ ∨ sector B c q p ≠ ⊥

def SectorTests : Prop :=
  ∀ p q : S, Gap p q → ∀ c ∈ active p q,
    ∀ U : Subrepresentation (part B (packet (n := n) r p q)), IsAtom U →
      let M := matrices B p q U
      finrank ℂ (intertwining B p q M) ≤ finrank ℂ (projectedSectors B c p q M)

variable {B} {c : S}

theorem sector_zero (hr : 0 < r)
    (sub : ∀ v ∈ sector B c p q, B.ρ (T c p) v = v → B.ρ (T c q) v = v) :
    sector B c p q = ⊥ := by
  apply bot_unique
  intro v hv
  have fix := sub v hv (sub_eq_zero.mp hv.1.1)
  exact (Submodule.mem_bot ℂ).mpr ((mean_fixes B hr fix).symm.trans hv.1.2)

variable [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x)
include w

omit [FiniteDimensional ℂ B] in
theorem different_fans : DifferentFans B := by
  intro i j gap k hk
  by_contra! zero
  obtain ⟨z,v,hv,fix⟩ := split_solution w gap hk
  have e : v = 0 := by
    have a : v.1 ∈ sector B k i j := hv.1
    have d : v.2 ∈ sector B k j i := hv.2
    rw [zero.1,Submodule.mem_bot] at a
    rw [zero.2,Submodule.mem_bot] at d
    exact Prod.ext a d
  apply w.fail
  apply packet_detect_next B _ w.ok w.size w.localize w.level w.irr gap z
  intro t
  have h := fix t
  rw [e,map_zero,add_zero] at h
  change B.ρ _ _ - b _ = _ at h
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))

theorem sector_tests : SectorTests B := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro i j ij k hk V simple M
  exact (Nat.le_mul_of_pos_left _ pos).trans (sector_bound w.ok w.size w.level w.irr ij hk
    (canLift_of_onto (onto_simple V simple)))

omit w
variable (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (hc : c ∈ active p q)
include ok size hr irr hc

omit [FiniteDimensional ℂ B] in
theorem detect_equal_fixed (gap : CyclicGap p q)
    (eq : LinearMap.ker (B.ρ (T c p) - 1) = LinearMap.ker (B.ρ (T c q) - 1)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have counter : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  rcases different_fans counter p q gap c hc with h|h
  · apply h
    exact sector_zero hr fun z hz _ => sub_eq_zero.mp
      (show z ∈ LinearMap.ker (B.ρ (T c q) - 1) by rw [← eq]; exact hz.1.1)
  apply h
  exact sector_zero hr fun z hz _ => sub_eq_zero.mp
    (show z ∈ LinearMap.ker (B.ρ (T c p) - 1) by rw [eq]; exact hz.1.1)

theorem detect_sector (pq : Gap p q)
    (U : Subrepresentation (part B (packet (n := n) r p q))) (atom : IsAtom U)
    (small : finrank ℂ (projectedSectors B c p q (matrices B p q U)) <
      finrank ℂ (intertwining B p q (matrices B p q U))) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have counter : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  exact small.not_ge (sector_tests counter p q pq c hc U atom)

end CatLib.Frobenius.External.Chord.PacketTest
