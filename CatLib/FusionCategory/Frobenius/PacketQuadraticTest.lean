/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:01:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketDeviations

/-! # A quadratic polynomial test for the first packet -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W]
def quadraticPart (M : End ℂ W) (a : ℂ) : End ℂ W :=
  (M - a • (1 : End ℂ W)) * (M - 1)

def quadraticCost [FiniteDimensional ℂ W] (p q : S) (M : S → End ℂ W) (a : S → ℂ) : ℕ :=
  ∑ i : ↥(active p q), finrank ℂ (LinearMap.range (quadraticPart (M i) (a i)))

theorem deviations_le (M : S → End ℂ W) (a : S → ℂ) (j : ↥(active p q)) :
    deviations (intersection p q M) (M j) (a j) ≤
      LinearMap.range (quadraticPart (M j) (a j)) := by
  rintro _ ⟨v,hv,rfl⟩
  change v ∈ intersection p q M at hv
  have h := j.property
  simp only [active,Finset.mem_erase] at h
  simp only [intersection,Submodule.mem_iInf] at hv
  obtain ⟨z,rfl⟩ := hv j h.2.1 h.1
  exact ⟨z,rfl⟩

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include w pq in
theorem quadratic_bound (U : Subrepresentation (part B N)) (a : S → ℂ) :
    finrank ℂ (intersection p q (matrices B p q U)) ≤
      quadraticCost p q (matrices B p q U) a := by
  apply (intersection_bound w pq U a).trans
  exact Finset.sum_le_sum fun j _ => Submodule.finrank_mono (deviations_le _ _ j)

include w pq qc first in
theorem quadratic_multiplicity (U : Subrepresentation (part B N)) (a : S → ℂ) :
    finrank ℂ (intertwining B p q (matrices B p q U)) ≤
      quadraticCost p q (matrices B p q U) a :=
  (common_bound w pq qc first _).trans (quadratic_bound w pq U a)

include w pq qc first in
theorem quadratic_weight (U : Subrepresentation (part B N)) (atom : IsAtom U) (a : S → ℂ) :
    let M := matrices B p q U
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ (testValues M (active p q)) ≤ quadraticCost p q M a := by
  intro M
  have sub : deletedValues p q M ≤ intersection p q M := by
    refine le_iInf fun i => le_iInf fun ip => le_iInf fun iq => ?_
    exact values_in_range M (by rw [active_card pq.lt.ne]; have := w.size; omega) i
      (by simp [active,ip,iq])
  have k := weighted w.ok w.size w.level w.irr pq qc first U atom
  apply (Nat.add_le_add_right k _).trans
  rw [loss_eq]
  exact (Submodule.finrank_mono sub).trans (quadratic_bound w pq U a)

include pq qc first in
theorem detect_quadratics (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (U : Subrepresentation (part B N)) (ne : U ≠ ⊥)
    (a : S → ℂ) (quad : ∀ i ∈ active p q, quadraticPart (matrices B p q U i) (a i) = 0) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  have pos := (multiplicity_pos w (.inl pq) U ne).trans_le (quadratic_multiplicity w pq qc first U a)
  apply pos.ne'
  unfold quadraticCost
  apply Finset.sum_eq_zero
  intro j _
  rw [quad j j.property,LinearMap.range_zero,finrank_bot]


end CatLib.Frobenius.External.Chord.PacketTest
